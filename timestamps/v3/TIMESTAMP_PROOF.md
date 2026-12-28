# Cryptographic Timestamp Proof — paper_almost_every_metric_distinct_minimal_submanifold_areas (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_almost_every_metric_distinct_minimal_submanifold_areas (v3)`
- **Proof Package Generated:** `2026-12-28 13:13:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6bc809db98d3c8e2929c5329d46cd00443e11948b74b8d0de87b966054de2e9f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 13:13:36 UTC** (signed by DigiCert, serial `0x44A9DE480A4D043BEEB95211C56B434A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 13:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf` | 584,323 | `27b35cb927653884c9351f91f5ec668de036f2b81701ad23d13eceb1fce29f2b` |
| `almost_every_metric_distinct_minimal_submanifold_areas_v3.tex` | 60,880 | `ba5f010201ae165b2727362b74fa4bdd279a92b73989266d78f4c84e144febc8` |
| `almost_every_metric_distinct_minimal_submanifold_areas_v3_source.zip` | 146,700 | `fad0dcb8f9054a316ffb9e69ef81ae5a6ad06a7cfa069d7b6a63ae2f8db93b0d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6bc809db98d3c8e2929c5329d46cd00443e11948b74b8d0de87b966054de2e9f`) at **`2026-12-28 13:13:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf.tsr` certifies `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf` (SHA-256 `27b35cb927653884c9351f91f5ec668de036f2b81701ad23d13eceb1fce29f2b`) at **`2026-12-28 13:13:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6bc809db98d3c8e2929c5329d46cd00443e11948b74b8d0de87b966054de2e9f`) — **Pending Bitcoin confirmation — submitted 2026-12-28 13:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf.ots` certifies `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf` (SHA-256 `27b35cb927653884c9351f91f5ec668de036f2b81701ad23d13eceb1fce29f2b`) — **Pending Bitcoin confirmation — submitted 2026-12-28 13:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25713779
- **GitHub:** https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25713779`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_almost_every_metric_distinct_minimal_submanifold_areas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_almost_every_metric_distinct_minimal_submanifold_areas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf` and `almost_every_metric_distinct_minimal_submanifold_areas_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
