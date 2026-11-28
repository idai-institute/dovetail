import { defineConfig } from "vite";
import react from "@vitejs/plugin-react-swc";

// keep: In development the Python API runs on :8780 (`pxc viewer serve`); in production it serves dist/ itself.
export default defineConfig({
  plugins: [react()],
  server: { port: 5174, proxy: { "/api": "http://127.0.0.1:8780" } },
});
