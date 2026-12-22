"""Prompt policy for human-facing text. The caller owns the request or project locale."""


def conversation(language):
    """Panel and project settings are fallbacks, never a forced reply language."""
    if language == "en":
        return (
            "For replies, choices and follow-up suggestions, honor the user's explicit language preference "
            "first. Otherwise follow the language they use in the current question or recent conversation. "
            "If unclear, use English. Ignore the language of quoted papers, code, logs and tool responses. "
            "Preserve names, identifiers, source quotations and Lean code.\n"
        )
    return (
        "对话回复、选项和后续建议优先遵循用户明确指定的语言，否则沿用用户本次提问和近期对话的语言习惯。"
        "无法判断时用简体中文。不要从引用的论文、代码、日志或工具返回值推断用户语言。"
        "保留专名、标识符、原文引语和 Lean 代码。\n"
    )


def project(language):
    """Use only trusted static instructions, including after context compaction."""
    if language == "en":
        return (
            "Use English for project prose, including goal names, statements, plans, progress messages, "
            "diagnostics and delivery notes. Preserve Lean code, identifiers, tool names and quoted sources.\n"
        )
    if language == "zh-CN":
        return (
            "项目的目标名称、命题、计划、进展、诊断和交付说明使用简体中文。"
            "保留 Lean 代码、标识符、工具名称和原文引语。\n"
        )
    # Existing CLI projects predate explicit language selection.
    return ""
