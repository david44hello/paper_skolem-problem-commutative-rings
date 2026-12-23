# Cryptographic Timestamp Proof — paper_skolem-problem-commutative-rings (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_skolem-problem-commutative-rings (v4)`
- **Proof Package Generated:** `2026-12-23 03:08:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fb3b82d1fe714d254b9796772d9585cd2a002c912878e04cb2caabcbb91ae245`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:08:07 UTC** (signed by DigiCert, serial `0xFC0949D01B46ED1933BAA9EB138E8D76`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_skolem_semiabelian_ml_v4.pdf` | 902,102 | `5eb4b8dc173fcf4fa99afd4356767ce4eb5cc80f6c954784dd69df4d72536139` |
| `goel_skolem_semiabelian_ml_v4.tex` | 178,356 | `7fa954b6654f7253728eb34993c481ea4c0cacbab587590ea345f4af7f547999` |
| `goel_skolem_semiabelian_ml_v4_source.zip` | 53,558 | `9aa8005a6468b9e9ab3d6d6f6bb8bb2acdb60e019448ab6bb16ed1a9aae483c2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fb3b82d1fe714d254b9796772d9585cd2a002c912878e04cb2caabcbb91ae245`) at **`2026-12-23 03:08:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_skolem_semiabelian_ml_v4.pdf.tsr` certifies `goel_skolem_semiabelian_ml_v4.pdf` (SHA-256 `5eb4b8dc173fcf4fa99afd4356767ce4eb5cc80f6c954784dd69df4d72536139`) at **`2026-12-23 03:08:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fb3b82d1fe714d254b9796772d9585cd2a002c912878e04cb2caabcbb91ae245`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_skolem_semiabelian_ml_v4.pdf.ots` certifies `goel_skolem_semiabelian_ml_v4.pdf` (SHA-256 `5eb4b8dc173fcf4fa99afd4356767ce4eb5cc80f6c954784dd69df4d72536139`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550276
- **GitHub:** https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550276`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_skolem-problem-commutative-rings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_skolem-problem-commutative-rings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_skolem_semiabelian_ml_v4.pdf` and `goel_skolem_semiabelian_ml_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
