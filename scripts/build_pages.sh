#!/usr/bin/env bash

set -euo pipefail

repository_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
site_directory=${1:-"${repository_root}/.pages-site"}

tenon_demo=${TENON_DEMO_SOURCE:-"${repository_root}/site-content/tenon/index.html"}
kakeya_report=${KAKEYA_REPORT_SOURCE:-"${repository_root}/site-content/kakeya"}
kakeya_retro=${KAKEYA_RETRO_SOURCE:-"${repository_root}/site-content/kakeya/retro/index.html"}

for required_path in "${tenon_demo}" "${kakeya_report}/index.html" "${kakeya_retro}"; do
  if [[ ! -e "${required_path}" ]]; then
    printf 'Missing Pages input: %s\n' "${required_path}" >&2
    exit 1
  fi
done

rm -rf -- "${site_directory}"
mkdir -p -- "${site_directory}/tenon" "${site_directory}/kakeya/retro"

cp -- "${tenon_demo}" "${site_directory}/tenon/index.html"
cp -R -- "${kakeya_report}/." "${site_directory}/kakeya/"
cp -- "${kakeya_retro}" "${site_directory}/kakeya/retro/index.html"

python3 - "${site_directory}/kakeya/index.html" <<'PY'
from pathlib import Path
import sys

report = Path(sys.argv[1])
content = report.read_text(encoding="utf-8")
content = content.replace(
    "../20261222-kakeya-retro/index.html",
    "retro/index.html",
)
report.write_text(content, encoding="utf-8")
PY

cat > "${site_directory}/index.html" <<'HTML'
<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="description" content="Tenon 与三维挂谷项目的静态发布入口">
  <title>Tenon 项目</title>
  <style>
    :root { color: #14213d; background: #f6f8fc; font: 16px/1.7 system-ui, sans-serif; }
    body { max-width: 760px; margin: 0 auto; padding: 12vh 24px; }
    main { background: white; border: 1px solid #dbe3f0; border-radius: 16px; padding: 32px; }
    h1 { margin-top: 0; }
    ul { display: grid; gap: 12px; padding-left: 20px; }
    a { color: #2448d6; }
  </style>
</head>
<body>
  <main>
    <h1>Tenon 项目</h1>
    <p>选择要打开的项目页面。</p>
    <ul>
      <li><a href="tenon/">Tenon · 多智能体证明系统演示</a></li>
      <li><a href="kakeya/">Kakeya · 三维挂谷项目验收报告</a></li>
    </ul>
  </main>
</body>
</html>
HTML

touch "${site_directory}/.nojekyll"
printf 'Pages site assembled at %s\n' "${site_directory}"
