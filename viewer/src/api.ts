import type { Run, RunSummary } from "./types";

async function get<T>(path: string): Promise<T> {
  const r = await fetch(`/api${path}`);
  const body = await r.json();
  if (!r.ok) throw new Error(body.error ?? `${r.status} ${path}`);
  return body as T;
}

export const api = {
  runs: () => get<RunSummary[]>("/runs"),
  run: (name: string) => get<Run>(`/runs/${name.split("/").map(encodeURIComponent).join("/")}`),
  transcript: (run: string, path: string) =>
    get<any[]>(`/transcript?run=${encodeURIComponent(run)}&path=${encodeURIComponent(path)}`),
};
