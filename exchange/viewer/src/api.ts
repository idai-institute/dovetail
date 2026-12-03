import type { Obj, Run, RunSummary } from "./types";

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
    get<Obj[]>(`/transcript?run=${encodeURIComponent(run)}&path=${encodeURIComponent(path)}`),
  terminal: (run: string, path: string) => get<Obj>(`/terminal?run=${encodeURIComponent(run)}&path=${encodeURIComponent(path)}`),
  chain: (run: string, transaction?: string) =>
    get<Obj>(`/chain?run=${encodeURIComponent(run)}${transaction ? `&transaction=${encodeURIComponent(transaction)}` : ""}`),
  authorInfo: () => get<Obj>("/author/info"),
  authorSessions: () => get<{ sessions: Obj[] }>("/author/sessions?limit=500"),
  authorSession: (id: string) => get<Obj>(`/author/sessions/${encodeURIComponent(id)}`),
  authorRuns: (id: string) => get<{ prompt: Obj; runs: Obj[] }>(`/author/sessions/${encodeURIComponent(id)}/runs`),
};

export interface ModuleSource { name: string; path: string; origin: string; text: string }
export const moduleSource = (run: string, name: string) =>
  fetch(`/api/module?run=${encodeURIComponent(run)}&name=${encodeURIComponent(name)}`).then(async (r) => {
    const body = await r.json();
    if (!r.ok) throw new Error(body.error ?? `module ${name}`);
    return body as ModuleSource;
  });
