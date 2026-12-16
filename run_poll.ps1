$ErrorActionPreference = "Continue"
$env:PYTHONUTF8 = "1"
$env:PATH = "F:\CodexStorage\npm-global;D:\Program Files\nodejs;D:\Users\Lenovo\AppData\Local\Programs\Python\Python314;D:\Users\Lenovo\AppData\Local\Programs\Python\Python314\Scripts;" + $env:PATH
$root = "d:\自媒体工作室\05_生产系统\overseas-ai-radar"
$logFile = Join-Path $root "logs\scheduler.log"
New-Item -ItemType Directory -Force -Path (Join-Path $root "logs") | Out-Null
$ts = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
Add-Content -Path $logFile -Value "[$ts] START poll" -Encoding UTF8
& "D:\Users\Lenovo\AppData\Local\Programs\Python\Python314\python.exe" -u (Join-Path $root "radar.py") --poll *>> $logFile
$code = $LASTEXITCODE
$ts2 = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
Add-Content -Path $logFile -Value "[$ts2] END poll exit=$code" -Encoding UTF8
exit $code
