# Cryptographic Timestamp Proof — paper_almost_every_metric_distinct_minimal_submanifold_areas (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_almost_every_metric_distinct_minimal_submanifold_areas (v2)`
- **Proof Package Generated:** `2026-12-26 19:10:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `762b0e50eaf0bb3d71ee52ebfa5e0cef5b7d1e21e9e831118ecbe046008a3e08`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 19:10:50 UTC** (signed by DigiCert, serial `0x6C97E3E5970BB808950EFF7E58260341`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 19:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf` | 457,075 | `7a4ec6c699d0c5756ddcd57d4f0b7506a2a63cd9bfbb318aa2bd70f9f96f3537` |
| `almost_every_metric_distinct_minimal_submanifold_areas_v2.tex` | 48,462 | `dc495cfa2c286dbd3c0ab0c12a4a165686700ac61a0873032f39337e0677b4d9` |
| `almost_every_metric_distinct_minimal_submanifold_areas_v2_source.zip` | 16,736 | `7270edb13e24100f65b1ee4b786d20acea987fcc9502602dd9880843e353c4fd` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `762b0e50eaf0bb3d71ee52ebfa5e0cef5b7d1e21e9e831118ecbe046008a3e08`) at **`2026-12-26 19:10:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf.tsr` certifies `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf` (SHA-256 `7a4ec6c699d0c5756ddcd57d4f0b7506a2a63cd9bfbb318aa2bd70f9f96f3537`) at **`2026-12-26 19:10:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `762b0e50eaf0bb3d71ee52ebfa5e0cef5b7d1e21e9e831118ecbe046008a3e08`) — **Pending Bitcoin confirmation — submitted 2026-12-26 19:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf.ots` certifies `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf` (SHA-256 `7a4ec6c699d0c5756ddcd57d4f0b7506a2a63cd9bfbb318aa2bd70f9f96f3537`) — **Pending Bitcoin confirmation — submitted 2026-12-26 19:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25663529
- **GitHub:** https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25663529`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_almost_every_metric_distinct_minimal_submanifold_areas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf` and `almost_every_metric_distinct_minimal_submanifold_areas_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
