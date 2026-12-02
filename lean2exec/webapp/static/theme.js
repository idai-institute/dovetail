// keep: Day/night switch for the Dovetail Auctions pages. Display only: it changes colours,
// nothing else. Loaded in <head>, so the saved choice applies before the page is
// drawn. Day is the default; the choice is kept in this browser.
// biome-ignore lint/suspicious/noRedundantUseStrict: keep: loaded as a classic browser script, not a module.
'use strict';
(() => {
  const KEY = 'dovetail-theme';
  const root = document.documentElement;
  let saved = null;
  try { saved = localStorage.getItem(KEY); } catch (e) { saved = null; }
  root.dataset.theme = saved === 'dark' ? 'dark' : 'light';

  function toggle() {
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'theme-toggle';
    const label = document.createElement('span');
    label.textContent = 'Night mode';
    const track = document.createElement('span');
    track.className = 'theme-track';
    track.append(document.createElement('span'));
    button.append(label, track);
    const sync = () => {
      const dark = root.dataset.theme === 'dark';
      button.setAttribute('aria-pressed', String(dark));
      button.title = dark ? 'Switch to day mode' : 'Switch to night mode';
    };
    button.addEventListener('click', () => {
      root.dataset.theme = root.dataset.theme === 'dark' ? 'light' : 'dark';
      try { localStorage.setItem(KEY, root.dataset.theme); } catch (e) { button.dataset.unsaved = 'true'; }
      sync();
    });
    sync();
    return button;
  }

  document.addEventListener('DOMContentLoaded', () => {
    const meta = document.querySelector('.top .meta');
    if (meta) meta.prepend(toggle());
  });
})();
