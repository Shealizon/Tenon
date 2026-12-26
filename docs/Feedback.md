# 用户反馈中心

桌面版和 CLI 默认共用当前系统用户的反馈库。默认位置是
`~/.local/state/tenon/feedback/history.sqlite3`，已设置 `XDG_STATE_HOME` 时使用
`$XDG_STATE_HOME/tenon/feedback/history.sqlite3`。原主库的编号、处理记录和截图路径保持不变。

- `tenon feedback list --latest 20` 汇总各工作区的反馈。加 `--run ID` 限定当前工作区中的项目。
- `tenon feedback show 12 --peek` 保留未读状态。只有在来源工作区中查看才会查询对应项目的后续事件。
- `tenon --home /工作区 feedback report --run ID` 读取本工作区的 Doctor 评估。项目 ID 相同的不同工作区各自保留记录。工作区标识取自绝对路径的摘要，迁移工作区路径后将视为另一个来源。

`--home` 或 `TENON_HOME` 仍控制项目、会话、账号等本地数据。反馈中心只收录已提交的反馈、处理记录和评估。来自其他工作区的确认截图单独保存在反馈库旁的 `images/`，不需要打开原来的对话。

## 导入旧库

先关闭旧版本的写入进程。对每个需要汇总的旧工作区执行一次以下命令。

```sh
tenon --home /旧工作区 --json feedback import
```

`ids` 给出旧编号到中心编号的对应关系。原库和对话回执保留原编号。重复导入跳过已收录的反馈和已有的评估，保留中心的处理决定。缺少已确认的截图会取消本次数据库导入，恢复图片后可重试。默认主库无需导入。

## 隔离运行

启动独立试用版或自动化测试时，为其指定独立工作区并设置 `TENON_FEEDBACK_HOME=local`。练习模式 `TENON_PRACTICE=1` 始终使用该工作区的反馈库。需要共用一套测试反馈时，可将 `TENON_FEEDBACK_HOME` 设为单独的绝对目录，数据库位于该目录下的 `feedback/`。嵌入式 Python 调用保持工作区本地存储，可在进程启动时调用 `tenon_runtime.feedback.configure()` 启用桌面版的默认策略。
