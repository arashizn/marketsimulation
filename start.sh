#!/usr/bin/env sh
# 一键启动 (macOS / Linux): sh start.sh [端口], 默认 8000
cd "$(dirname "$0")" || exit 1
PORT="${1:-8000}"
PY=$(command -v python3 || command -v python)
if [ -z "$PY" ]; then
    echo "未找到 Python。请先安装 Python 3.9 或以上版本。"
    exit 1
fi
# 3 秒后尝试自动打开浏览器
( sleep 3; (command -v open >/dev/null && open "http://localhost:$PORT") || (command -v xdg-open >/dev/null && xdg-open "http://localhost:$PORT") ) >/dev/null 2>&1 &
exec "$PY" server.py "$PORT"
