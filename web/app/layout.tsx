import type { Metadata } from 'next';
import type { ReactNode } from 'react';
import './styles.css';

export const metadata: Metadata = {
  title: 'Normenexplorer · German Legal Lean',
  description: 'BGB und HGB durchsuchen und ausführbare Lean-Fälle zu § 10 HGB vergleichen.',
};

export default function RootLayout({ children }: { children: ReactNode }) {
  return <html lang="de"><body>{children}</body></html>;
}
