# GitHub Pages 发布

仓库中的 `deploy-pages.yml` 会把两个静态项目放进同一个 GitHub Pages 站点。

- `/tenon/` 发布 `site-content/tenon/index.html`
- `/kakeya/` 发布 `site-content/kakeya`
- `/kakeya/retro/` 提供 Kakeya 原始复盘页面

根路径会显示两个入口。构建脚本会修正 Kakeya 报告指向原始复盘的相对链接，并写入 `.nojekyll`。

## 启用方式

1. 将 `site-content/` 和新增文件提交到 GitHub 仓库。无需提交 `output/Kakeya/.lake` 等构建缓存。
2. 在仓库设置的 Pages 页面把发布源设为 GitHub Actions。
3. 推送到 `main`，或在 Actions 页面手动运行 `Deploy project pages`。

部署完成后，工作流会在 `github-pages` 环境中显示实际网址。

当前方案发布的是静态页面。Tenon 的本地运行器和交互式后端需要服务器环境，GitHub Pages 不会启动它们。

如果两个项目的目录已经调整，可以通过 `TENON_DEMO_SOURCE`、`KAKEYA_REPORT_SOURCE` 和 `KAKEYA_RETRO_SOURCE` 覆盖构建脚本的默认路径。
手动运行工作流时也可以在输入栏填写仓库相对路径。
