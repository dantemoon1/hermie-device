# hermie-device

Device access and browser routing plugin for [Hermie](https://github.com/dantemoon1/hermes-bot) on Mac, iPhone, and iPad.

## What it adds

- **Mac & iPhone device access:** Lets bots read Calendar, Reminders, Contacts, Messages, Notes, Files, Health, and Location (or run commands when Full access is enabled on Mac), always gated by per-device permissions in Hermie.
- **Paired Mac browser routing:** Routes remote Hermes browsing through an awake paired Mac’s home network and real Chromium browser over your authenticated gateway connection, with isolated per-bot profiles by default and automatic fallback to your server’s Bot Browser.
- **Open iPhone / iPad browser routing:** Opt-in Tier 2 fallback that browses inside Hermie’s isolated in-app `WKWebView` over your cellular or Wi-Fi connection while the app is open, with live Watch and Face ID / AutoFill Take Control.
- **Live Browser Watch & Take Control:** Watch server-side bot browsing live in chat and take over input for sign-ins or CAPTCHAs.

## Install

Install or update directly from Hermie in **Settings → Browser** or **Settings → Plugins**, or from your Hermes host:

```sh
hermes plugins install https://github.com/dantemoon1/hermie-device
```

Restart Hermes after installing or updating.
