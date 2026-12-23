# Cryptographic Timestamp Proof — paper_anderson-quantum-diffusion-no-time-limit (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_anderson-quantum-diffusion-no-time-limit (v4)`
- **Proof Package Generated:** `2026-12-23 02:05:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `069b8d2f1835b6afea52ac27197dd80bf481ebd94ae12dc5b8b231af14ed58a8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:05:36 UTC** (signed by DigiCert, serial `0x23B3C8314ED6BC7C6EAC8A3D7DEF5B8D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `anderson_quantum_diffusion_no_time_limit_v4.pdf` | 851,657 | `762863a0ff32d61e712520eb4ea05940f744ab4bc8673dfabca19a0c2de2aa50` |
| `anderson_quantum_diffusion_no_time_limit_v4.tex` | 144,057 | `49602eebebaaabfa34b9f2480e6ef593766874b315b4888934f0645c60e33e21` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `069b8d2f1835b6afea52ac27197dd80bf481ebd94ae12dc5b8b231af14ed58a8`) at **`2026-12-23 02:05:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `anderson_quantum_diffusion_no_time_limit_v4.pdf.tsr` certifies `anderson_quantum_diffusion_no_time_limit_v4.pdf` (SHA-256 `762863a0ff32d61e712520eb4ea05940f744ab4bc8673dfabca19a0c2de2aa50`) at **`2026-12-23 02:05:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `069b8d2f1835b6afea52ac27197dd80bf481ebd94ae12dc5b8b231af14ed58a8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `anderson_quantum_diffusion_no_time_limit_v4.pdf.ots` certifies `anderson_quantum_diffusion_no_time_limit_v4.pdf` (SHA-256 `762863a0ff32d61e712520eb4ea05940f744ab4bc8673dfabca19a0c2de2aa50`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549029
- **GitHub:** https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549029`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `anderson_quantum_diffusion_no_time_limit_v4.pdf` and `anderson_quantum_diffusion_no_time_limit_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
