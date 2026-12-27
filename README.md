# Ransford — Core Lemmas 2.2, 2.3 and 3.1 (Lean 4)

This is the self-contained source subset of the manuscript-aligned project verified on 26 December 2026. The three lemma statements and proofs in the 27 December revised manuscript are byte-for-byte identical to their counterparts in the verified original. Their exact TeX excerpts are included.

## Entry point
Open CoreLemmas.lean. It audits these six kernel declarations, representing three mathematical lemmas:

- Lemma 2.2: Ransford.Manuscript.lemma_2_2
- Lemma 2.3: Ransford.Manuscript.lemma_2_3_upper_exists, lemma_2_3_upper, lemma_2_3_lower_exists, lemma_2_3_lower
- Lemma 3.1: Ransford.Manuscript.lemma_3_1

All six historical kernel reports contain only [propext, Classical.choice, Quot.sound].
OriginalCoreAxiomReports.txt quotes the actual prior logs. The unchanged dependency modules and their original logs are included; some contain ancillary declarations from the earlier version because the original imports require them. No example-only modules or old Article entry point are included.

This package does NOT certify the newly strengthened Theorem 1.1, Corollary 1.2, or Remark 4.4.

## Reproduce

Lean 4.37.1, Mathlib v4.37.1 (commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Install elan, Git, Python 3; open with the Lean extension in VS Code. On Windows use WSL Ubuntu or another Bash environment.

    lake update
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Ransford*.lean | sort -u)
    bash check.sh

This compiles the original dependency source files and then checks CoreLemmas.lean, rejects warnings/errors/sorryAx, and runs the audit verifier. Until the new package is independently rerun, the supplied logs represent the already verified source, not a fresh compiler run.

## 中文
本包只把三项核心数学引理作为展示入口，保留其依赖源码和原编译日志。与最新论文逐字比较，三个引理及证明均未修改。新版全文新增结论不在此核验范围内。可直接用 VS Code + Lean 4 扩展查看，使用上述命令重现。
