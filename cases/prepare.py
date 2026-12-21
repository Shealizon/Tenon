#!/usr/bin/env python3
"""Export an unstarted proof case. This command never runs Lean or a model."""

import argparse
import json
from pathlib import Path
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.35.0"


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def small_workspace(folder, name, requires=()):
    folder.mkdir()
    (folder / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
    config = f'name = "{name}"\ndefaultTargets = ["{name}"]\n'
    packages = []
    for dependency, path in requires:
        config += f'\n[[require]]\nname = "{dependency}"\npath = "{path}"\n'
        packages.append(
            {
                "name": dependency,
                "type": "path",
                "dir": path,
                "scope": "",
                "copy": False,
                "inherited": False,
                "configFile": "lakefile.toml",
                "manifestFile": "lake-manifest.json",
            }
        )
    config += f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\n'
    (folder / "lakefile.toml").write_text(config, encoding="utf-8")
    write_json(
        folder / "lake-manifest.json",
        {
            "name": name,
            "version": "1.3.0",
            "lakeDir": ".lake",
            "packagesDir": ".lake/packages",
            "packages": packages,
            "fixedToolchain": False,
        },
    )


def nat_target(workspace, module, decl, args, proposition, imports="import Init"):
    statement = f"({' '.join(args)} : Nat) : {proposition}"
    return {
        "workspace": workspace,
        "file": module.replace(".", "/") + ".lean",
        "decl": decl,
        "header": f"{imports}\n\ntheorem {decl} {statement} := by",
        "check": f"import {module}\nexample {statement} := {decl} {' '.join(args)}\n",
    }


def nat(out):
    small_workspace(out / "main", "Demo")
    return {"nat": {"kind": "leaf", "statement": "任意自然数 n 满足 n + 0 = n。"}}, {
        "nat": nat_target("main", "Demo.Main", "Demo.addZero", "n", "n + 0 = n"),
    }


def queue(out, *, wide=False):
    """More independent signatures than slots, with no solutions or saved state."""
    small_workspace(out / "main", "Demo")
    statements = {
        "addSwap": "x + y = y + x",
        "mulSwap": "x * y = y * x",
        "addLeft": "x ≤ x + y",
        "addRight": "y ≤ x + y",
        "maxLeft": "x ≤ max x y",
        "maxRight": "y ≤ max x y",
    }
    if wide:
        statements.update(
            minLeft="min x y ≤ x",
            minRight="min x y ≤ y",
            subBound="x - y ≤ x",
            addCancel="x + y - y = x",
            minSwap="min x y = min y x",
            maxSwap="max x y = max y x",
        )
    goals = {
        "wide" if wide else "queue": dict(
            kind="group",
            statement="自然数的运算与序关系",
            children=list(statements),
            via="各项独立验收。" if wide else "六项独立验收。",
        )
    }
    targets = {}
    for key, statement in statements.items():
        goals[key] = dict(kind="leaf", statement=f"对任意自然数 x、y，{statement}。")
        targets[key] = nat_target("main", "Demo." + key, "Demo." + key, "xy", statement)
    return goals, targets


def compose(out):
    small_workspace(out / "left", "LeftPart")
    small_workspace(out / "right", "RightPart")
    small_workspace(out / "main", "Combined", (("LeftPart", "../left"), ("RightPart", "../right")))
    goals = {
        "compose": {
            "statement": "对自然数 x、y、z，证明 (x + y) + z = y + (x + z)。",
            "children": ["left", "right"],
            "via": "调用两个子结论，先交换前两个加数，再改变括号位置。",
        },
        "left": {"kind": "leaf", "statement": "证明自然数加法交换律 x + y = y + x。"},
        "right": {"kind": "leaf", "statement": "证明自然数加法结合律 (x + y) + z = x + (y + z)。"},
    }
    targets = {
        "left": nat_target("left", "LeftPart.Commute", "LeftPart.commute", "xy", "x + y = y + x"),
        "right": nat_target(
            "right", "RightPart.Associate", "RightPart.associate", "xyz", "(x + y) + z = x + (y + z)"
        ),
        "compose": nat_target(
            "main",
            "Combined.Main",
            "Combined.reorder",
            "xyz",
            "(x + y) + z = y + (x + z)",
            "import LeftPart.Commute\nimport RightPart.Associate",
        ),
    }
    targets["compose"]["context"] = "\n".join(
        targets[k]["header"].split("theorem ")[1].removesuffix(" := by") for k in ("left", "right")
    )
    return goals, targets


def chain(out):
    """A three-level graph in one workspace, sharing a single leaf. No solutions."""
    small_workspace(out / "main", "Demo")
    goals, targets = {}, {}
    for key, proposition, children in (
        ("step", "n ≤ n + 1", []),
        ("two", "n ≤ n + 2", ["step"]),
        ("three", "n ≤ n + 3", ["step", "two"]),
        ("chain", "n ≤ n + 5", ["two", "three"]),
    ):
        item = goals[key] = dict(statement=f"对任意自然数 n，证明 {proposition}。")
        if children:
            item.update(children=children, via="逐项调用直接依赖，合成所需的不等式。")
        else:
            item["kind"] = "leaf"
        imports = ["import Demo." + child for child in children]
        targets[key] = nat_target(
            "main", "Demo." + key, "Demo." + key, "n", proposition, "\n".join(imports) or "import Init"
        )
    return goals, targets


TEMPLATES = {
    "nat": nat,
    "compose": compose,
    "queue": queue,
    "wide": lambda out: queue(out, wide=True),
    "chain": chain,
}


def prepare(name, output, *, runs=ROOT / "runs"):
    output = Path(output).expanduser().absolute()
    if output.is_symlink() or output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"请使用新的或空的输出目录 {output}")
    output = output.resolve()
    runs = Path(runs).expanduser().resolve()
    if output.is_relative_to(runs):
        raise ValueError("模板输出目录不能位于原有 runs 中")
    output.parent.mkdir(parents=True, exist_ok=True)
    plan = "plan.json"
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".prepare-") as tmp:
        out = Path(tmp) / "template"
        out.mkdir()
        goals, targets = TEMPLATES[name](out)
        case = {"plan": plan, "goal": name, "targets": targets}
        write_json(out / "case.json", case)
        write_json(out / plan, {"root": name, "validation": "lean", "goals": goals})
        out.rename(output)
    return {
        "template": str(output),
        "plan": plan,
        "goal": name,
        "workspaces": list(dict.fromkeys(t["workspace"] for t in targets.values())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=tuple(TEMPLATES))
    parser.add_argument("output", type=Path)
    parser.add_argument("--runs", type=Path, default=ROOT / "runs", help="禁止在此运行目录中生成模板")
    args = parser.parse_args()
    try:
        result = prepare(args.case, args.output, runs=args.runs)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
