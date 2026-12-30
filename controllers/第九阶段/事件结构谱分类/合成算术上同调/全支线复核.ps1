[CmdletBinding()]
param(
    [switch]$Full,
    [switch]$WithAdaptive,
    [string]$Python = "python"
)
$ErrorActionPreference = 'Stop'
$parts = @(
    '.', '重数分界', '循环接口', '最优表', '对称性', '联合划分', '换份作用',
    '相位与反相', '列与共同归还', '多份循环', '方形与记录', '记录预算的渐近谱', '回程与记忆', '两码与截面', '两份两码', '分叉配对与上同调', '真实分叉', '配对读数', '三份两码', '多份奇偶', '五十二类与三轴', '最后一条保留轴', '全表与共同归还', '两种方向与奇圈', '九个提前登记点', '可见环境与复位', '任意阶障碍', '方向数与渐近谱', '借用与归还', '前驱与分数覆盖', '整数周期与乘积'
)
if ($WithAdaptive) { $parts += '../许可与并发/自适应' }
$flags = @('-B', '-u', 'verify.py')
if (-not $Full) { $flags += '--quick' }
$count = 0
$before = @{}
foreach ($part in $parts) {
    $dir = Join-Path $PSScriptRoot $part
    $file = Join-Path $dir 'verified.json'
    $before[$part] = (Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash
}
foreach ($part in $parts) {
    $dir = Join-Path $PSScriptRoot $part
    Push-Location -LiteralPath $dir
    try {
        Write-Output "RUN $part"
        if ($part -eq '循环接口') {
            $publicCycle = Join-Path $PSScriptRoot '../../../cycle_snapshot.py'
            if ($Full) { & $Python -B -u $publicCycle }
            else { & $Python -B -u $publicCycle --quick }
        } else {
            & $Python @flags
        }
        if ($LASTEXITCODE -ne 0) { throw "复核失败 $part ($LASTEXITCODE)" }
        $count += 1
    } finally {
        Pop-Location
    }
}
foreach ($part in $parts) {
    $file = Join-Path (Join-Path $PSScriptRoot $part) 'verified.json'
    if ((Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash -ne $before[$part]) {
        throw "复核期间证书发生变化 $part"
    }
}
$mode = if ($Full) { 'FULL' } else { 'QUICK' }
Write-Output "PASS $mode $count suites"
