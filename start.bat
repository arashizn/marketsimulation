@echo off
chcp 65001 >nul
cd /d "%~dp0"
set PORT=%1
if "%PORT%"=="" set PORT=8000

where python >nul 2>nul
if errorlevel 1 (
    echo 未找到 Python。请先安装 Python 3.9 或以上版本: https://www.python.org/downloads/
    echo 安装时请勾选 "Add Python to PATH"。
    pause
    exit /b 1
)

rem 3 秒后自动打开浏览器
start "" cmd /c "timeout /t 3 >nul & start http://localhost:%PORT%"
python server.py %PORT%
pause
