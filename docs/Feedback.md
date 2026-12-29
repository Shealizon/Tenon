# 用户反馈中心

桌面版和 CLI 默认共用当前系统用户的反馈库。默认位置是
`~/.local/state/tenon/feedback/history.sqlite3`，已设置 `XDG_STATE_HOME` 时使用
`$XDG_STATE_HOME/tenon/feedback/history.sqlite3`。原主库的编号、处理记录和截图路径保持不变。

- `tenon feedback list --latest 20` 只列出当前工作区的反馈。加 `--run ID` 限定当前工作区中的项目。
- `tenon feedback show 12 --peek` 保留未读状态。只有在来源工作区中查看才会查询对应项目的后续事件。
- `tenon --home /工作区 feedback report --run ID` 读取本工作区的 Doctor 评估。项目 ID 相同的不同工作区各自保留记录。同一目录升级、重启或更换端口保留身份。
- 仅在主反馈库目录下，管理员可以用 `tenon feedback list --all-workspaces` 做本机只读汇总。日志和详情也支持此选项。修改状态要回到原工作区。

工作区首次写反馈时会生成私有的 `.feedback-key`。请随工作区备份，不要分享或放入项目导出包。反馈库仅登记与目录绑定的公开指纹，JSON 字段为 `panel_id`。旧库首次写入前按原目录范围读取，保留编号和事件。密钥不匹配时停止访问，需恢复原文件。更换数据目录将视为新的来源。此隔离用于同一系统用户的多套本地工作区，仍需依靠系统权限保护数据库。

`--home` 或 `TENON_HOME` 仍控制项目、会话、账号等本地数据。反馈中心只收录已提交的反馈、处理记录和评估。来自其他工作区的确认截图单独保存在反馈库旁的 `images/`，不需要打开原来的对话。

## 我的反馈

设置中的「我的反馈」仅列出当前工作区的记录。可以按状态或来源筛选，按标题、编号或项目搜索。查看详情和截图不改变处理状态。处理备注默认仅供维护者使用，以 `公开说明：` 开头的备注会显示给该工作区用户。不要在公开说明中填写密钥、路径或其他用户的信息。

用默认主库运行 `tenon feedback list --all-workspaces` 时，列表也会读取
`~/.local/share/tenon/*/workspace` 下当前用户私有、身份匹配的独立反馈库。只查一层安装目录，跳过链接和备份。
相同编号按来源区分，已导入的记录以主库处理结果为准。其他位置可加 `--include-local /独立工作区`，可重复指定。
独立库的详情与日志在来源工作区查询。此操作不迁移数据，不改变「我的反馈」的可见范围。


## 参与讨论

在「我的反馈」点加号新建，展开后可回复、引用或编辑。更多选项里可以改正文、补充证据、填写署名和关联。用 `#12` 精确检索编号，多个词以空格分隔。关闭后可重新打开。修改保留前后内容，讨论在本工作区内可见。

```sh
tenon --json feedback issue --search '核验 T03'
tenon --json feedback issue 12
printf '%s' '{"title":"示例","detail":"核验记录缺少声明","tags":["交付"]}' | tenon --json feedback issue --write
```

```python
from tenon_runtime import Workspace

ws = Workspace.open()
item = ws.call("feedback.issue", id=12)
ws.call("feedback.write", id=item["id"], revision=item["revision"],
        message="已复现，补充核验日志", quote=item["updates"][0]["id"],
        status="in_progress", author="本机测试者",
        links=["entity:T03", "event:152", "branch:main"])
```

- CLI 的 `--write` 和 `feedback.write` 使用相同字段。创建时可指定 `run`，默认为 `global`。网络重试可复用同一 `request_id` 与相同请求体，独立提交请使用新标识。更新以编号定位，过期提交会被拒绝。保留原有回复，更正时引用原回复并说明变更。
- `tags` 和 `links` 传完整列表，省略保留原值，空列表清除。支持 `issue:`、`entity:`、`event:`、`commit:`、`branch:`、`diff:`、`fix:`。只校验本工作区的反馈编号。Git 关联仅保存标识，不访问仓库。
- 操作渠道由服务端记录。面板默认显示用户，CLI 与工作区 API 分别标注来源。请求中的 `author` 是自述。受信任的本机宿主可在核对授权和操作范围后调用 `feedback.collaborate(home, body, channel="model")`。只有宿主在独立验证身份后才可传入 `verified_actor`，不能从模型或客户端请求体读取此值。项目参与者的凭据不授予工作区权限。

## 手工反馈与截图

运行 `tenon feedback add` 可直接登记问题，无需登录模型。用 `--run global` 反馈首次配置等跨项目问题，项目内的问题填写相应的运行 ID。

```sh
tenon feedback add --run global --category ux --priority P3 \
  --title '安装暂停后仍显示正在准备' --detail '组件状态与页底说明不一致' \
  --evidence '首次设置，安装 Lean 时点暂停' --image '安装暂停.png'
```

每个 `--image` 指定一张本机 PNG，最多 4 张，每张不超过 4 MiB。请先避开私密内容。截图校验后复制到反馈库，来源为 `manual`，无需经过对话。用 `tenon feedback show 编号 --peek` 查看路径并保留未读状态。

## 导入旧库

先关闭旧版本的写入进程。对每个需要汇总的旧工作区执行一次以下命令。

```sh
tenon --home /旧工作区 --json feedback import
```

`ids` 给出旧编号到中心编号的对应关系。原库和对话回执保留原编号。重复导入跳过已收录的反馈和已有的评估，保留中心的处理决定。缺少已确认的截图会取消本次数据库导入，恢复图片后可重试。默认主库无需导入。

## 隔离运行

启动独立试用版或自动化测试时，为其指定独立工作区并设置 `TENON_FEEDBACK_HOME=local`。练习模式 `TENON_PRACTICE=1` 始终使用该工作区的反馈库。需要共用一套测试反馈时，可将 `TENON_FEEDBACK_HOME` 设为单独的绝对目录，数据库位于该目录下的 `feedback/`。嵌入式 Python 调用保持工作区本地存储，可在进程启动时调用 `tenon_runtime.feedback.configure()` 启用桌面版的默认策略。
