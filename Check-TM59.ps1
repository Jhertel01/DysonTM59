$ErrorActionPreference = "Stop"
Set-Location -LiteralPath $PSScriptRoot
$version = (& lean --version | Out-String).Trim()
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.8\.0[, ]') {
  throw "Please use the installed Lean 4.8.0. Found: $version"
}
foreach ($line in Get-Content -LiteralPath "SHA256SUMS") {
  if ($line -notmatch '^([0-9a-f]{64})  (.+)$') { throw "Invalid manifest entry: $line" }
  $want = $Matches[1]; $file = $Matches[2]
  if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash -ne $want) {
    throw "File hash mismatch: $file"
  }
}
$mods = @("TuringMachine/Types","TuringMachine/TapeNumber","TuringMachine/TM59","DYCP",
          "Core59","DYR2","DYR5","DBLX","Search59","Audit")
$run = Join-Path $PSScriptRoot ("run-" + [guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path (Join-Path $run "TuringMachine") | Out-Null
foreach ($mod in $mods) { Copy-Item -LiteralPath "$mod.lean" -Destination (Join-Path $run "$mod.lean") }
Copy-Item -LiteralPath "lean-toolchain" -Destination $run
$reference = @(Get-Content -LiteralPath "reference-axioms.log")
Set-Location -LiteralPath $run
$env:LEAN_PATH = $run
$log = Join-Path $run "TM59-check.log"
$version | Out-File $log -Width 4096
foreach ($mod in $mods) {
  "Checking $mod" | Tee-Object -FilePath $log -Append
  $output = @(& lean -j 1 -M 2048 -o "$mod.olean" "$mod.lean" 2>&1)
  $rc = $LASTEXITCODE
  if ($output.Count -gt 0) {
    $output | Out-File $log -Append -Width 4096
    $output | Out-Host
  }
  if ($rc -ne 0) { throw "Lean exited with code $rc. Log: $log" }
}
$rows = @(Get-Content $log | Where-Object { $_ -match "depends on axioms:|does not depend on any axioms" })
if ($rows.Count -ne 120 -or $reference.Count -ne 120) { throw "Expected 120 axiom reports. Log: $log" }
for ($i=0; $i -lt 120; $i++) {
  if ($rows[$i] -cne $reference[$i]) { throw "Different axiom report at index $i. Log: $log" }
}
Write-Host "PASS: TM59 blank-tape halting iff not S; 120 axiom reports match. Log: $log"
