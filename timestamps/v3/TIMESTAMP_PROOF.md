# Cryptographic Timestamp Proof — paper_anderson-quantum-diffusion-no-time-limit (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_anderson-quantum-diffusion-no-time-limit (v3)`
- **Proof Package Generated:** `2026-12-23 01:24:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `690cee835eedf09103de1b6d1b4ccc507610a0c5563c7a3aa1d6c3eeb5731760`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:24:20 UTC** (signed by DigiCert, serial `0x3ED692ED531B66FE0483A7C07140A8BD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `anderson_quantum_diffusion_no_time_limit_v3.pdf` | 851,315 | `fbd95dc06977bd877b28746c17c79cb68fb69816d4ccca221b5dd3127153c4e8` |
| `anderson_quantum_diffusion_no_time_limit_v3.tex` | 143,778 | `ff3100421c5cfb9182337969891ce1824300bc8619b6ddf016c361ee2e071494` |
| `anderson_quantum_diffusion_no_time_limit_v3_source.zip` | 46,407 | `af3abb35da98a8da85cc9070dd6908dd178542596594dc1f0ff6e3d3a24092a3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `690cee835eedf09103de1b6d1b4ccc507610a0c5563c7a3aa1d6c3eeb5731760`) at **`2026-12-23 01:24:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `anderson_quantum_diffusion_no_time_limit_v3.pdf.tsr` certifies `anderson_quantum_diffusion_no_time_limit_v3.pdf` (SHA-256 `fbd95dc06977bd877b28746c17c79cb68fb69816d4ccca221b5dd3127153c4e8`) at **`2026-12-23 01:24:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `690cee835eedf09103de1b6d1b4ccc507610a0c5563c7a3aa1d6c3eeb5731760`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `anderson_quantum_diffusion_no_time_limit_v3.pdf.ots` certifies `anderson_quantum_diffusion_no_time_limit_v3.pdf` (SHA-256 `fbd95dc06977bd877b28746c17c79cb68fb69816d4ccca221b5dd3127153c4e8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548471
- **GitHub:** https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548471`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_anderson-quantum-diffusion-no-time-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `anderson_quantum_diffusion_no_time_limit_v3.pdf` and `anderson_quantum_diffusion_no_time_limit_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
