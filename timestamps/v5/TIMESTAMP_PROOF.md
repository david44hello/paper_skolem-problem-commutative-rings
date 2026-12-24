# Cryptographic Timestamp Proof — paper_skolem-problem-commutative-rings (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_skolem-problem-commutative-rings (v5)`
- **Proof Package Generated:** `2026-12-24 21:02:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `502c0087582a181a13058866ebd3993db27db9205a81580b89ebf2fe647d8181`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 21:02:16 UTC** (signed by DigiCert, serial `0xC5434A33A3014430A89D97193862F32F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 21:02 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_skolem_semiabelian_ml_v5.pdf` | 895,219 | `e22f310caff822868042a9e2760efe1e54b60708c9bf4416da4b5989823b7298` |
| `goel_skolem_semiabelian_ml_v5.tex` | 179,379 | `c22fa92afbc7d3311f933aa36f13812c59c273df558d45016cf8f06cbd50bb1c` |
| `goel_skolem_semiabelian_ml_v5_source.zip` | 53,708 | `94e62e6648c3c137e63211f95e64141224cf3cb14809d1aa2d112701cb84b046` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `502c0087582a181a13058866ebd3993db27db9205a81580b89ebf2fe647d8181`) at **`2026-12-24 21:02:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_skolem_semiabelian_ml_v5.pdf.tsr` certifies `goel_skolem_semiabelian_ml_v5.pdf` (SHA-256 `e22f310caff822868042a9e2760efe1e54b60708c9bf4416da4b5989823b7298`) at **`2026-12-24 21:02:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `502c0087582a181a13058866ebd3993db27db9205a81580b89ebf2fe647d8181`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_skolem_semiabelian_ml_v5.pdf.ots` certifies `goel_skolem_semiabelian_ml_v5.pdf` (SHA-256 `e22f310caff822868042a9e2760efe1e54b60708c9bf4416da4b5989823b7298`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25614019
- **GitHub:** https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v5
- **Wayback Machine** (`https://zenodo.org/records/25614019`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_skolem-problem-commutative-rings/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_skolem-problem-commutative-rings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_skolem-problem-commutative-rings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_skolem_semiabelian_ml_v5.pdf` and `goel_skolem_semiabelian_ml_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
