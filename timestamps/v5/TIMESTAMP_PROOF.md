# Cryptographic Timestamp Proof — paper_anderson-quantum-diffusion-no-time-limit (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_anderson-quantum-diffusion-no-time-limit (v5)`
- **Proof Package Generated:** `2026-12-24 01:52:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3633be3d7fab0c13a4339fccb60e3805378e688e8ac20d765ed0c24d8a2c70fc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:52:18 UTC** (signed by DigiCert, serial `0xF8C676B51BB890A7F8D93E4EE37ED65F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:52 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `anderson_quantum_diffusion_no_time_limit_v5.pdf` | 846,515 | `31c2573b03c3b7274270d009585ae2535dcb33ba41a1139f2930e32b1f1dd931` |
| `anderson_quantum_diffusion_no_time_limit_v5.tex` | 144,512 | `ff8b552f6a5372c26415a81366e83d6df1c7e5ed0858690a7acd2887cd5d6988` |
| `anderson_quantum_diffusion_no_time_limit_v5_source.zip` | 46,490 | `88442cd033b0f046275e54a4b25e9e3a34652c55899f04047523df487109c322` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3633be3d7fab0c13a4339fccb60e3805378e688e8ac20d765ed0c24d8a2c70fc`) at **`2026-12-24 01:52:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `anderson_quantum_diffusion_no_time_limit_v5.pdf.tsr` certifies `anderson_quantum_diffusion_no_time_limit_v5.pdf` (SHA-256 `31c2573b03c3b7274270d009585ae2535dcb33ba41a1139f2930e32b1f1dd931`) at **`2026-12-24 01:52:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3633be3d7fab0c13a4339fccb60e3805378e688e8ac20d765ed0c24d8a2c70fc`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `anderson_quantum_diffusion_no_time_limit_v5.pdf.ots` certifies `anderson_quantum_diffusion_no_time_limit_v5.pdf` (SHA-256 `31c2573b03c3b7274270d009585ae2535dcb33ba41a1139f2930e32b1f1dd931`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25577581
- **GitHub:** https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25577581`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_anderson-quantum-diffusion-no-time-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `anderson_quantum_diffusion_no_time_limit_v5.pdf` and `anderson_quantum_diffusion_no_time_limit_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
