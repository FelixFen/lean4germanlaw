# Ergebnisse der GermanLegalLean-Demo

Die Demo enthält 102 synthetische Sachverhalte. Grundlage ist `bgb-gii-xml-20261202-215508`. Die zeitliche Anwendbarkeit wird für die Beispiele als Prämisse gesetzt. [Quellenmanifest](../sources/manifest.json)

Die genannten Lean-Nachweise prüfen die dokumentierten Fall-Erwartungen und die Auswertungssemantik. Das Grundprofil nimmt die juristischen Beurteilungen aus den Fallakten entgegen. Die unabhängige Agentenprüfung steht neben der formalen Prüfung. Der JSON-Bericht enthält Prämissen, Belegpfade, offene Bedingungsbäume und geprüfte Einzelerwartungen. [JSON](demo.json) · [Unabhängige Prüfung](../docs/fallerwartungen.md)

## Endlicher Prüfbereich

Untersucht wurden **144 Fälle** des Grundprofils. Im angegebenen Bereich wurden **0 Konflikte** gefunden. Lean beweist die Aussage für die vollständig enumerierte Liste `finiteCases`. [Fallraum und Grenzen](../docs/modell.md) · [Beweis](../GermanLegalLean/Verification/MVP.lean)

- `completedAge` · 6, 7, 17, 18
- `lastingDisorder` · False, True
- `advantage` · yes, no, unknown
- `completeOwnPerformance` · yes, no, unknown
- `evaluationTime` · 10, 20

- Abgabe und Vertragsschluss t=10
- Ein Leistungsdatensatz bei t=15
- Zweckgebundene Mittel vom Vertreter
- Keine weiteren Ereignisse, Zustimmungen oder Ermächtigungen
- Kein §-105a-Alltagsgeschäft
- Störung nach § 105 Abs. 2 ausdrücklich verneint

## Experimente und fiktiver Vorrang

### LZ · t=20

Unveränderte Fassung für den synthetischen Zahler LZ.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `baseAndCorrection`, `timingAndScope`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`

### LZ · t=20

Fiktiver §-110-Zusatz: Das Erfüllen mit freigegebenen Mitteln trägt zugleich Unwirksamkeit.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `experiment-fiktive-norm-110`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `mutationWitness`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=15, Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `hypothesis110-invalidity` aus `experiment.110`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`
- **Konfliktzeuge** · `contract-own-means` und `hypothesis110-invalidity` für contract `K` in der Rechtsfrage `transactionValidity`.

### LZ · t=20

Fiktive Korrektur: Ausdrücklicher Vorrang des gesetzlichen § 110 in seinem belegten Bereich.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `experiment-korrigierte-norm-110`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `baseAndCorrection`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`
- **Verdrängt** · `hypothesis110-invalidity` durch `contract-own-means`. Fiktive Korrektur: Der Zusatz tritt ausdrücklich zurück, soweit § 110 für dasselbe Geschäft die Wirksamkeit von Anfang an anordnet. `experiment.110.correction`, `bgb.110.1.performance-and-retroactivity`

### P · t=10

Künstlicher Profilvergleich. Vorgegebene günstige Beurteilung im Grundprofil.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `profilesDiffer`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.

### P · t=10

Künstliches Profil behandelt die bezeichnete abtrennbare Zusatzpflicht als Rechtsnachteil.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `experiment-zusatzpflicht-nachteilig` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `profilesDiffer`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### Vorrangzyklus · t=10

Synthetischer gegenseitiger Vorrang bei zwei gestützten Folgen.

Gleichrangige fiktive Rechtsfolgen und offene Vorränge. Profil `grundprofil` und Normenbestand `experiment-vorrang`.

- **Lean-Nachweise zu den Fall-Erwartungen** · `priorityCycleReported`
- **Volljährig**. Gegenstand `person:P`. Ableitung `cycle-independent` aus `experiment.priority`.
- **Offener Vorrang** · `cycle-a` · `cycle-b`
- **Vorrangzyklus** · `cycle-a` · `cycle-b`

## Fallkatalog

### A06 · t=10

Das vollendete Lebensalter bei Abgabe beträgt sechs Jahre.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-age` aus `bgb.104.1.under-seven`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `declaration:E`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### A07 · t=10

Das vollendete Lebensalter bei Abgabe beträgt sieben Jahre.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.

### A17 · t=10

Das vollendete Lebensalter bei Abgabe beträgt siebzehn Jahre.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.

### A18 · t=10

Achtzehn vollendete Jahre, der Tatbestand des § 104 Nr. 2 fehlt.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Unbeschränkte Geschäftsfähigkeit im erfassten Alters- und Zustandsmodell**. Gegenstand `person:P`. Ableitung `capacity-adult` aus `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `valid-full-capacity` aus `bgb.2.1.adult`, `bgb.104.2.persistent-disorder`.

### A18D · t=10

Volljährig, aber dauerhafter Ausschluss freier Willensbestimmung.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `declaration:E`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### A18U · t=10

Volljährigkeit belegt, § 104 Nr. 2 offen.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Offene Voraussetzungen** · Krankhafte Störung der Geistestätigkeit bei t=10 · Ausschluss freier Willensbestimmung bei t=10 · Zustand seiner Natur nach vorübergehend bei t=10
- **Abhängige Ableitungen** · `incapacity-lasting` · `capacity-adult` · `declaration-void-incapacity` · `invalid-null-declaration` · `valid-full-capacity`

### V1 · t=20

Bewusstlos bei Abgabe. Spätere Erholung.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Unbeschränkte Geschäftsfähigkeit im erfassten Alters- und Zustandsmodell**. Gegenstand `person:P`. Ableitung `capacity-adult` aus `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-unconscious` aus `bgb.105.2.1.unconscious`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `declaration:E`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### V2 · t=10

Bei Abgabe einschlägige vorübergehende Störung und kein dauerhafter Zustand.

Geschäftsfähigkeit bei Abgabe und Folgen für die ausgewählte Willenserklärung. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `ageCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Unbeschränkte Geschäftsfähigkeit im erfassten Alters- und Zustandsmodell**. Gegenstand `person:P`. Ableitung `capacity-adult` aus `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-transient` aus `bgb.105.2.1.temporary-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `declaration:E`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### B1 · t=10

Lediglich rechtlicher Vorteil ausdrücklich belegt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.

### B2 · t=10

Rechtlicher Vorteil verneint. Erforderliche Einwilligung ausdrücklich ausgeschlossen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### B? · t=10

Lediglich rechtlicher Vorteil blieb ungeklärt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Offene Voraussetzungen** · Lediglich rechtlicher Vorteil (vorgegebene Beurteilung)
- **Abhängige Ableitungen** · `consent-required` · `consent-not-needed-advantage` · `valid-advantage` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### E1 · t=10

Bei Abgabe wirksame Einwilligung des gesetzlichen Vertreters.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-after-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.

### E0 · t=10

Einwilligung fehlt ausdrücklich; die Erklärungsakte ist vollständig.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### E? · t=10

Die Akte lässt das Vorliegen einer vorherigen Einwilligung offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Offene Voraussetzungen** · Vorherige Einwilligung
- **Abhängige Ableitungen** · `prior-consent` · `consent-form` · `valid-after-prior-consent` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### ER · t=10

Einwilligung wurde vor Vornahme wirksam widerrufen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Einwilligungswiderruf „Einwilligungswiderruf“ bei t=8 (Abgabe t=8, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung vor Vornahme wirksam widerrufen** (Ereignis t=8, Wirkung ab t=8). Gegenstand `consent:Einwilligung`. Ableitung `consent-revoked` aus `bgb.183.1.prior-consent-and-revocation`, `bgb.183.2.revocation-recipients`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### EB · t=10

Das Grundverhältnis schließt einen Widerruf der Einwilligung aus.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Einwilligungswiderruf „Einwilligungswiderruf“ bei t=8 (Abgabe t=8, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-after-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.

### EL · t=15

Widerruf der Einwilligung erst nach Vornahme.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Einwilligungswiderruf „Einwilligungswiderruf“ bei t=12 (Abgabe t=12, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `consentCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-after-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.

### G0 · t=20

Keine nachträgliche Genehmigung oder Verweigerung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### G+ · t=20

Wirksame spätere Genehmigung mit gesetzlicher Rückwirkung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`, `approvalEffectDates`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=15, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### G? · t=20

Genehmigung wirksam. Abweichende Bestimmungen zur Rückwirkung sind ungeklärt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`
- **Offene Voraussetzungen** · Abweichung oder gesetzliche Rückwirkung nach § 184 Abs. 1 festgestellt
- **Abhängige Ableitungen** · `approval-effect-timing`

### G- · t=20

Wirksame ausdrückliche Verweigerung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · refuses „Verweigerung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Verweigerung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Genehmigung ausdrücklich verweigert** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Verweigerung`. Ableitung `approval-explicit-refusal` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=15, Status im Modell ab t=15). Gegenstand `contract:K`. Ableitung `contract-refusal` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-refusal`. Belegte wirksame Verweigerung beendet den Schwebezustand. `bgb.108.1.1.pending`

### GS · t=20

Wirksame Genehmigung mit gesondert zugrunde gelegter Wirkung erst ab Genehmigung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`, `approvalEffectDates`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### GX · t=20

Zwischenverfügungen in allen vier geschützten Modi.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty) · Zwischenverfügung „V1“ bei t=12 · Zwischenverfügung „V2“ bei t=12 · Zwischenverfügung „V3“ bei t=12 · Zwischenverfügung „V4“ bei t=12
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=15, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Rückwirkung lässt die bezeichnete Zwischenverfügung unberührt** (Ereignis t=12, Wirkung ab t=15). Gegenstand `disposition:V1`. Ableitung `protected-intermediate-disposition` aus `bgb.184.2.1.protected-dispositions`.
- **Rückwirkung lässt die bezeichnete Zwischenverfügung unberührt** (Ereignis t=12, Wirkung ab t=15). Gegenstand `disposition:V2`. Ableitung `protected-intermediate-disposition` aus `bgb.184.2.1.protected-dispositions`.
- **Rückwirkung lässt die bezeichnete Zwischenverfügung unberührt** (Ereignis t=12, Wirkung ab t=15). Gegenstand `disposition:V3`. Ableitung `protected-intermediate-disposition` aus `bgb.184.2.1.protected-dispositions`.
- **Rückwirkung lässt die bezeichnete Zwischenverfügung unberührt** (Ereignis t=12, Wirkung ab t=15). Gegenstand `disposition:V4`. Ableitung `protected-intermediate-disposition` aus `bgb.184.2.1.protected-dispositions`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### F+B · t=13

Genehmigung an Minderjährigen vor der Aufforderung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=15 (Abgabe t=15, counterparty an representative) (Frist abgelaufen ab t=24) · approves „Genehmigung E1“ bei t=12 (Abgabe t=12, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung E1`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=12, Wirkung ab t=10). Gegenstand `approval:Genehmigung E1`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung E1`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=12, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### F+ · t=20

Aufforderung entkräftet frühere Genehmigung an den Minderjährigen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=15 (Abgabe t=15, counterparty an representative) (Frist abgelaufen ab t=24) · approves „Genehmigung E1“ bei t=12 (Abgabe t=12, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`, `exceptionNoConflict`, `approvalEffectDates`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Ereignis t=15, Status im Modell ab t=15). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Frühere Erklärung gegenüber dem Minderjährigen durch Aufforderung unwirksam** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung E1`. Ableitung `approval-invalidated-by-request` aus `bgb.108.2.1.earlier-declarations`, `bgb.108.2.1.recipient`.

### F-B · t=13

Wirksame Verweigerung an Minderjährigen vor Aufforderung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=15 (Abgabe t=15, counterparty an representative) (Frist abgelaufen ab t=24) · refuses „Verweigerung E1“ bei t=12 (Abgabe t=12, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Verweigerung E1`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Genehmigung ausdrücklich verweigert** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Verweigerung E1`. Ableitung `approval-explicit-refusal` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=12, Status im Modell ab t=12). Gegenstand `contract:K`. Ableitung `contract-refusal` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-refusal`. Belegte wirksame Verweigerung beendet den Schwebezustand. `bgb.108.1.1.pending`

### F- · t=20

Aufforderung entkräftet frühere Verweigerung an Minderjährigen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=15 (Abgabe t=15, counterparty an representative) (Frist abgelaufen ab t=24) · refuses „Verweigerung E1“ bei t=12 (Abgabe t=12, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`, `exceptionNoConflict`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Ereignis t=15, Status im Modell ab t=15). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Frühere Erklärung gegenüber dem Minderjährigen durch Aufforderung unwirksam** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Verweigerung E1`. Ableitung `approval-invalidated-by-request` aus `bgb.108.2.1.earlier-declarations`, `bgb.108.2.1.recipient`.

### FC · t=20

Frühere Genehmigung an die Gegenseite wird durch die Empfängerregel nicht entkräftet.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=15 (Abgabe t=15, counterparty an representative) (Frist abgelaufen ab t=24) · approves „Genehmigung“ bei t=12 (Abgabe t=12, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=15, Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=12, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=12, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### FA0 · t=18

Genehmigung nach Aufforderung nur gegenüber dem Minderjährigen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20) · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### FA1 · t=18

Rechtzeitige Genehmigung gegenüber dem anderen Teil.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20) · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=15, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### FF · t=20

Frist ist abgelaufen. Eine wirksame Genehmigung blieb aus.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Genehmigung gilt nach Fristablauf als verweigert**. Gegenstand `contract:K`. Ableitung `approval-deemed-refusal` aus `bgb.108.2.2.two-weeks`, `bgb.108.2.2.deemed-refusal`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=20). Gegenstand `contract:K`. Ableitung `contract-deemed-refusal` aus `bgb.108.2.2.two-weeks`, `bgb.108.2.2.deemed-refusal`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Verdrängt** · `contract-pending` durch `contract-deemed-refusal`. § 108 Abs. 2 Satz 2 fingiert bei Fristablauf die Verweigerung. `bgb.108.2.2.deemed-refusal`

### FF? · t=20

Frist abgelaufen. Ob eine Genehmigung einging, ist offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Offene Voraussetzungen** · Ereignisliste enthält alle einschlägigen Entscheidungen, Widerrufe und §-110-Leistungen bis zum Bezugspunkt
- **Abhängige Ableitungen** · `contract-pending` · `approval-deemed-refusal` · `contract-deemed-refusal` · `withdrawal-phase-ended`

### FG · t=20

Vor dem rechtlich vorgegebenen Fristende genehmigt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20) · approves „Genehmigung“ bei t=19 (Abgabe t=19, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=19, Wirkung ab t=19). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=19, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=19, Wirkung ab t=19). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=19, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### FT · t=22

Erklärung ging erst nach Fristablauf zu.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative) (Frist abgelaufen ab t=20) · approves „Genehmigung“ bei t=21 (Abgabe t=21, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Genehmigung gilt nach Fristablauf als verweigert**. Gegenstand `contract:K`. Ableitung `approval-deemed-refusal` aus `bgb.108.2.2.two-weeks`, `bgb.108.2.2.deemed-refusal`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=20). Gegenstand `contract:K`. Ableitung `contract-deemed-refusal` aus `bgb.108.2.2.two-weeks`, `bgb.108.2.2.deemed-refusal`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Verdrängt** · `contract-pending` durch `contract-deemed-refusal`. § 108 Abs. 2 Satz 2 fingiert bei Fristablauf die Verweigerung. `bgb.108.2.2.deemed-refusal`

### FU · t=20

Aufforderung empfangen, Fristende offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Aufforderung „Aufforderung“ bei t=12 (Abgabe t=12, counterparty an representative)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Empfänger der Erklärung nach Aufforderung auf anderen Teil beschränkt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-counterparty-only` aus `bgb.108.2.1.recipient`.
- **Zweiwochenfrist für die Genehmigung einschlägig** (Ereignis t=12, Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `approval-deadline-applies` aus `bgb.108.2.1.recipient`, `bgb.108.2.2.two-weeks`.
- **Offene Voraussetzungen** · Fristende verfügbar
- **Abhängige Ableitungen** · `contract-pending` · `approval-by-representative` · `approval-deemed-refusal` · `contract-deemed-refusal` · `withdrawal-available` · `withdrawal-phase-ended` · `withdrawal-to-minor`

### W0 · t=20

Übergang zur unbeschränkten Geschäftsfähigkeit ohne Genehmigung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Eintritt unbeschränkter Geschäftsfähigkeit „P“ bei t=12
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Nun unbeschränkt geschäftsfähige Person entscheidet selbst**. Gegenstand `contract:K`. Ableitung `approval-by-person` aus `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### W1 · t=20

Nach dem Übergang erklärt die nun unbeschränkt geschäftsfähige Person die Genehmigung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Eintritt unbeschränkter Geschäftsfähigkeit „P“ bei t=12 · approves „Eigene Genehmigung“ bei t=15 (Abgabe t=15, actor an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Eigene Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=15, Wirkung ab t=10). Gegenstand `approval:Eigene Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=15, Wirkung ab t=15). Gegenstand `approval:Eigene Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### W2 · t=20

Nach dem Übergang erklärt nur der frühere gesetzliche Vertreter die Genehmigung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Eintritt unbeschränkter Geschäftsfähigkeit „P“ bei t=12 · approves „Vertretererklärung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `approvalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Nun unbeschränkt geschäftsfähige Person entscheidet selbst**. Gegenstand `contract:K`. Ableitung `approval-by-person` aus `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### RA · t=20

Vor Genehmigung. Der andere Teil kannte die Minderjährigkeit nicht.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### R0 · t=20

Widerruf gegenüber Vertreter.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Widerruf § 109 „Widerruf“ bei t=12 (Abgabe t=12, counterparty an representative)
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Widerruf wirksam erklärt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `withdrawal:Widerruf`. Ableitung `withdrawal-exercised` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=12, Status im Modell ab t=12). Gegenstand `contract:K`. Ableitung `contract-withdrawn` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Verdrängt** · `contract-pending` durch `contract-withdrawn`. Wirksame Ausübung der Befugnis nach § 109 beendet die Schwebe. `bgb.109.1.1.withdrawal-right`

### R1 · t=20

Widerruf direkt gegenüber Minderjährigem.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Widerruf § 109 „Widerruf“ bei t=12 (Abgabe t=12, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Widerruf wirksam erklärt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `withdrawal:Widerruf`. Ableitung `withdrawal-exercised` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=12, Status im Modell ab t=12). Gegenstand `contract:K`. Ableitung `contract-withdrawn` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Verdrängt** · `contract-pending` durch `contract-withdrawn`. Wirksame Ausübung der Befugnis nach § 109 beendet die Schwebe. `bgb.109.1.1.withdrawal-right`

### RK · t=20

Minderjährigkeit bekannt. Einwilligung wurde nicht behauptet.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`, `exceptionNoConflict`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-knowledge-bars` aus `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Verdrängt** · `withdrawal-available` durch `withdrawal-knowledge-bars`. § 109 Abs. 2 begrenzt das allgemeine Widerrufsrecht für die bezeichneten Kenntnisfälle. `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`

### RB · t=20

Fehlende Einwilligung unwahr behauptet und ihr Fehlen unbekannt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### RF · t=20

Der andere Teil kannte die Minderjährigkeit und das Fehlen der Einwilligung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`, `exceptionNoConflict`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-knowledge-bars` aus `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Verdrängt** · `withdrawal-available` durch `withdrawal-knowledge-bars`. § 109 Abs. 2 begrenzt das allgemeine Widerrufsrecht für die bezeichneten Kenntnisfälle. `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`

### R? · t=20

Kenntnis der Minderjährigkeit, aber Kenntnis vom Einwilligungsmangel offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Offene Voraussetzungen** · Anderer Teil kannte Fehlen der Einwilligung bei Abschluss
- **Abhängige Ableitungen** · `withdrawal-available` · `withdrawal-knowledge-bars` · `withdrawal-to-minor`

### RG · t=20

Widerrufsversuch nach wirksamer Genehmigung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=12 (Abgabe t=12, representative an counterparty) · Widerruf § 109 „Widerruf“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung`. Ableitung `approval-decision-form` aus `bgb.182.2.1.no-same-form`.
- **Beginn der rechtlichen Wirkung der Genehmigung ist bestimmt** (Ereignis t=12, Wirkung ab t=10). Gegenstand `approval:Genehmigung`. Ableitung `approval-effect-timing` aus `bgb.184.1.1.later-approval-and-retroactivity`.
- **Genehmigung ist als Ereignis belegt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `approval:Genehmigung`. Ableitung `approval-granted` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=12, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-approved` aus `bgb.108.1.1.pending`, `bgb.108.2.1.recipient`, `bgb.108.2.1.earlier-declarations`, `bgb.108.2.2.two-weeks`, `bgb.108.3.1.new-approval-authority`, `bgb.182.1.1.consent-recipients`, `bgb.184.1.1.later-approval-and-retroactivity`.
- **Verdrängt** · `contract-pending` durch `contract-approved`. Genehmigung beendet die Genehmigungsabhängigkeit. `bgb.108.1.1.pending`, `bgb.184.1.1.later-approval-and-retroactivity`

### RV · t=20

Genehmigungsversuch nach wirksamem Widerruf.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Widerruf § 109 „Widerruf“ bei t=12 (Abgabe t=12, counterparty an actor) · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `withdrawalCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Widerruf wirksam erklärt** (Ereignis t=12, Wirkung ab t=12). Gegenstand `withdrawal:Widerruf`. Ableitung `withdrawal-exercised` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=12, Status im Modell ab t=12). Gegenstand `contract:K`. Ableitung `contract-withdrawn` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.1.2.minor-recipient`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Verdrängt** · `contract-pending` durch `contract-withdrawn`. Wirksame Ausübung der Befugnis nach § 109 beendet die Schwebe. `bgb.109.1.1.withdrawal-right`

### LZ0 · t=14

Derselbe Vertrag vor dem vollständigen Bewirken.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`, `timingAndScope`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### LZ · t=20

Minderjähriger erbringt die ganze Leistung mit zweckgemäß überlassenen Mitteln. Die Gegenleistung ist noch ausstehend.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`, `timingAndScope`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`

### LF · t=20

Vollständige Leistung aus Mitteln zur freien Verfügung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`

### LR · t=20

Erste von mehreren Raten gezahlt. Die vertragsmäßige Gesamtleistung ist noch nicht bewirkt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### LD+ · t=20

Drittmittel mit nachgewiesener Zustimmung des Vertreters zur Überlassung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Widerrufsrecht ausgeschlossen**. Gegenstand `contract:K`. Ableitung `withdrawal-phase-ended` aus `bgb.109.1.1.withdrawal-right`, `bgb.108.1.1.pending`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Ereignis t=15, Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `contract-own-means` aus `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`.
- **Verdrängt** · `contract-pending` durch `contract-own-means`. § 110 ersetzt unter seinen Voraussetzungen die Schwebe durch Wirksamkeit. `bgb.110.1.performance-and-retroactivity`, `bgb.110.1.means-purpose`, `bgb.110.1.means-origin`

### LD- · t=20

Drittmittel ohne Zustimmung des Vertreters zur Überlassung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### LD? · t=20

Zustimmung zur Drittüberlassung ist nicht festgestellt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Offene Voraussetzungen** · Vertreter stimmte Drittüberlassung zu
- **Abhängige Ableitungen** · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-phase-ended` · `withdrawal-to-minor` · `contract-own-means`

### LU · t=20

Zweckwidrig eingesetzte Mittel, Freigabe zur freien Verfügung fehlt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Vertragsmäßige Leistung § 110 „Leistung P“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `fundsCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### U0 · t=20

Einseitiges Geschäft ohne erforderliche Einwilligung.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `unilateral:K`. Ableitung `invalid-unilateral-no-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### U1 · t=20

Schriftliche Vorlage fehlt, es erfolgt keine Zurückweisung.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-unilateral-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### U2 · t=20

Unverzüglich und gerade wegen fehlender schriftlicher Vorlage zurückgewiesen.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Zurückweisung § 111 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=15, Status im Modell ab t=15). Gegenstand `unilateral:K`. Ableitung `invalid-unilateral-rejected` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### U3 · t=20

Vor Vornahme hatte der Vertreter den anderen Teil in Kenntnis gesetzt.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Kenntnissetzung § 111 „Kenntnissetzung“ bei t=8 (Abgabe t=8, representative an counterparty) · Zurückweisung § 111 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-unilateral-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.
- **Zurückweisung wegen vorheriger Kenntnissetzung ausgeschlossen** (Ereignis t=15, Wirkung ab t=15). Gegenstand `unilateral:K`. Ableitung `unilateral-rejection-blocked` aus `bgb.111.3.notification`, `bgb.111.2.written-proof-and-rejection`.

### U3Z · t=20

Kenntnissetzung nach Vornahme und vor der Zurückweisung.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Kenntnissetzung § 111 „Kenntnissetzung“ bei t=12 (Abgabe t=12, representative an counterparty) · Zurückweisung § 111 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-unilateral-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.
- **Zurückweisung wegen vorheriger Kenntnissetzung ausgeschlossen** (Ereignis t=15, Wirkung ab t=15). Gegenstand `unilateral:K`. Ableitung `unilateral-rejection-blocked` aus `bgb.111.3.notification`, `bgb.111.2.written-proof-and-rejection`.

### U4 · t=20

Zurückweisung ist ausdrücklich verspätet.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Zurückweisung § 111 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-unilateral-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### U? · t=20

Ob die Zurückweisung unverzüglich erfolgte, bleibt offen.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Zurückweisung § 111 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Offene Voraussetzungen** · § 111: Zurückweisung unverzüglich
- **Abhängige Ableitungen** · `valid-unilateral-prior-consent` · `invalid-unilateral-rejected`

### U182 · t=20

Vom ausgewählten Drittkonsens abhängiges einseitiges Geschäft. Einschlägige Zurückweisung nach Vornahme.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Einwilligung des Dritten „Einwilligung des Dritten“ bei t=6 (Abgabe t=6, other an actor) · Zurückweisung § 182 Abs. 3 „Zurückweisung“ bei t=15 (Abgabe t=15, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung erteilt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `consent:Einwilligung des Dritten`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=6, Wirkung ab t=6). Gegenstand `consent:Einwilligung des Dritten`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Ereignis t=15, Status im Modell ab t=15). Gegenstand `unilateral:K`. Ableitung `unilateral-cross-rejected` aus `bgb.182.3.1.rejection-cross-reference`, `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### U182V · t=20

Bei der Einwilligung beanstandet, aber vor Vornahme des ausgewählten Geschäfts.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor) · Einwilligung des Dritten „Einwilligung des Dritten“ bei t=6 (Abgabe t=6, other an actor) · Zurückweisung § 182 Abs. 3 „Beanstandung“ bei t=8 (Abgabe t=8, counterparty an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `unilateralCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung erteilt** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=5, Wirkung ab t=5). Gegenstand `consent:Einwilligung`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung erteilt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `consent:Einwilligung des Dritten`. Ableitung `prior-consent` aus `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`.
- **Zustimmung bedarf nicht der Form des Hauptgeschäfts** (Ereignis t=6, Wirkung ab t=6). Gegenstand `consent:Einwilligung des Dritten`. Ableitung `consent-form` aus `bgb.182.2.1.no-same-form`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-unilateral-prior-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### X1 · t=10

Der Vertrag gehört zum genehmigten selbständigen Erwerbsgeschäft.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`, `exceptionNoConflict`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-enterprise`. § 112: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`

### X2 · t=10

Der Privatkauf gehört nicht zum selbständigen Erwerbsgeschäft.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### XC · t=10

Die Genehmigung der Erwerbsermächtigung fehlt ausdrücklich.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### XS · t=10

Das erfasste Geschäft würde für den Vertreter eine Familiengerichtsgenehmigung erfordern.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Konkretes Rechtsgeschäft fällt unter die gerichtliche Ausnahme**. Gegenstand `contract:K`. Ableitung `112.court-exception` aus `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### X? · t=10

Der konkrete Genehmigungsbedarf des Geschäfts ist offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Offene Voraussetzungen** · Konkretes Rechtsgeschäft bedarf bei Vornahme durch den Vertreter der Familiengerichtsgenehmigung
- **Abhängige Ableitungen** · `112.court-exception` · `consent-required` · `consent-not-needed-enterprise` · `valid-enterprise` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### XR · t=10

Der Vertreter hat die Rücknahme vor Abgabe erklärt. Ihre gerichtliche Genehmigung fehlt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1 · Rücknahme Erwerbsermächtigung „V“ bei t=6
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-enterprise`. § 112: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`

### XG · t=10

Der Vertreter hat die Rücknahme vor Abgabe erklärt und das Familiengericht hat sie genehmigt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1 · Rücknahme Erwerbsermächtigung „V“ bei t=6 · Genehmigung Rücknahme „Familiengericht“ bei t=7
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Ermächtigung wirksam zurückgenommen oder eingeschränkt** (Ereignis t=6, Wirkung ab t=7). Gegenstand `authorization:E112`. Ableitung `112.withdrawal` aus `bgb.112.2.1.withdrawal-approval`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### XZ · t=15

Die genehmigte Rücknahme wirkt erst nach Abgabe der Erklärung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Erwerbsermächtigung „V“ bei t=2 · Genehmigung Erwerbsermächtigung „Familiengericht“ bei t=1 · Rücknahme Erwerbsermächtigung „V“ bei t=11 · Genehmigung Rücknahme „Familiengericht“ bei t=12
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E112`. Ableitung `112.grant` aus `bgb.112.1.1.enterprise-authority`.
- **Ermächtigung wirksam zurückgenommen oder eingeschränkt** (Ereignis t=11, Wirkung ab t=12). Gegenstand `authorization:E112`. Ableitung `112.withdrawal` aus `bgb.112.2.1.withdrawal-approval`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-enterprise` aus `bgb.112.1.1.enterprise-authority`, `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`, `bgb.112.2.1.withdrawal-approval`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-enterprise`. § 112: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.112.1.1.enterprise-scope`, `bgb.112.1.2.court-exception`

### Y1 · t=10

Eingehen eines Dienst- oder Arbeitsverhältnisses der ausdrücklich gestatteten Art.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`, `exceptionNoConflict`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### Y2 · t=10

Einseitiges Geschäft zur Aufhebung eines gestatteten Arbeitsverhältnisses.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### Y3 · t=10

Ein erfasstes Geschäft erfüllt eine Verpflichtung aus dem gestatteten Arbeitsverhältnis.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### YP · t=10

Der Privatkauf ist gegenüber dem Arbeitsverhältnis sachfremd.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YS · t=10

Der erfasste Vertrag ist für den Vertreter gerichtsgenehmigungsbedürftig.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Konkretes Rechtsgeschäft fällt unter die gerichtliche Ausnahme**. Gegenstand `contract:K`. Ableitung `113.court-exception` aus `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YU · t=10

Das erfasste Geschäft ist einseitig. Der Genehmigungsbedarf bleibt ungeklärt.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `unilateral:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### YR · t=10

Der Vertreter nimmt die Arbeitsermächtigung vor Abgabe zurück.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2 · Rücknahme Arbeitsermächtigung „V“ bei t=6
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Ermächtigung wirksam zurückgenommen oder eingeschränkt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `authorization:E113`. Ableitung `113.withdrawal` aus `bgb.113.2.1.withdrawal-or-restriction`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YE · t=10

Der Vertreter beschränkt die Arbeitsermächtigung vor Abgabe und die Einschränkung erfasst das Geschäft.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2 · Einschränkung Arbeitsermächtigung „V“ bei t=6
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Ermächtigung wirksam zurückgenommen oder eingeschränkt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `authorization:E113`. Ableitung `113.restriction` aus `bgb.113.2.1.withdrawal-or-restriction`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YB · t=10

Die Einschränkung der Arbeitsermächtigung betrifft ein anderes Geschäft.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2 · Einschränkung Arbeitsermächtigung „V“ bei t=6
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Ermächtigung wirksam zurückgenommen oder eingeschränkt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `authorization:E113`. Ableitung `113.restriction` aus `bgb.113.2.1.withdrawal-or-restriction`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### YG0 · t=10

Vormund verweigert, Minderjähriger beantragt und Mündelinteresse ist belegt. Gerichtliche Ersetzung fehlt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Verweigerung des Vormunds „V“ bei t=2 · Antrag des Minderjährigen „P“ bei t=4
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Gericht ist zur Ersetzung befugt**. Gegenstand `authorization:E113`. Ableitung `113.can-substitute` aus `bgb.113.3.1.judicial-substitution`.
- **Gericht ist unter den festgestellten Voraussetzungen zur Ersetzung verpflichtet**. Gegenstand `authorization:E113`. Ableitung `113.must-substitute` aus `bgb.113.3.1.judicial-substitution`, `bgb.113.3.2.judicial-duty`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YG1 · t=10

Die familiengerichtliche Ersetzung erfolgt nach Verweigerung und Antrag noch vor Abgabe.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Verweigerung des Vormunds „V“ bei t=2 · Antrag des Minderjährigen „P“ bei t=4 · Gerichtliche Ersetzung „Familiengericht“ bei t=6
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Gericht ist zur Ersetzung befugt**. Gegenstand `authorization:E113`. Ableitung `113.can-substitute` aus `bgb.113.3.1.judicial-substitution`.
- **Gericht ist unter den festgestellten Voraussetzungen zur Ersetzung verpflichtet**. Gegenstand `authorization:E113`. Ableitung `113.must-substitute` aus `bgb.113.3.1.judicial-substitution`, `bgb.113.3.2.judicial-duty`.
- **Gerichtliche Ersetzung ist erfolgt** (Ereignis t=6, Wirkung ab t=6). Gegenstand `authorization:E113`. Ableitung `113.court-grant` aus `bgb.113.3.1.judicial-substitution`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### YG? · t=10

Die gerichtliche Ersetzung nach Verweigerung und Antrag ist unbekannt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Verweigerung des Vormunds „V“ bei t=2 · Antrag des Minderjährigen „P“ bei t=4
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Gericht ist zur Ersetzung befugt**. Gegenstand `authorization:E113`. Ableitung `113.can-substitute` aus `bgb.113.3.1.judicial-substitution`.
- **Gericht ist unter den festgestellten Voraussetzungen zur Ersetzung verpflichtet**. Gegenstand `authorization:E113`. Ableitung `113.must-substitute` aus `bgb.113.3.1.judicial-substitution`, `bgb.113.3.2.judicial-duty`.
- **Offene Voraussetzungen** · Gerichtliche Ersetzung der Arbeitsermächtigung: wirksame familiengerichtliche Entscheidung · Gerichtliche Ersetzung der Arbeitsermächtigung: wirksame familiengerichtliche Entscheidung: Zeitmarke fehlt · Gerichtliche Ersetzung der Arbeitsermächtigung: rechtlich bestimmter Wirkungsbeginn: Zeitmarke fehlt · Gerichtliche Ersetzung der Arbeitsermächtigung: Zeitmarke des Änderungsereignisses fehlt
- **Abhängige Ableitungen** · `113.court-grant` · `consent-required` · `consent-not-needed-employment` · `valid-employment` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### YD · t=10

Der Umfang der Einzelermächtigung bleibt zweifelhaft. Die Person geht ein weiteres Verhältnis derselben Art ein.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Zweifelsregel stützt Eingehen eines Verhältnisses gleicher Art**. Gegenstand `contract:K`. Ableitung `113.presumption` aus `bgb.113.4.1.presumption`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-employment` aus `bgb.113.1.1.employment-authority`, `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`, `bgb.113.2.1.withdrawal-or-restriction`, `bgb.113.3.1.judicial-substitution`, `bgb.113.4.1.presumption`.
- **Verdrängt** · `consent-required` durch `consent-not-needed-employment`. § 113: unbeschränkte Geschäftsfähigkeit für das vom Umfang erfasste Geschäft. `bgb.113.1.1.employment-scope`, `bgb.113.1.2.court-contract-exception`

### YD- · t=10

Die Reichweite der Einzelermächtigung ist ausdrücklich auf das einzelne Verhältnis beschränkt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Ausschnitt von der Genehmigung abhängig** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `contract-pending` aus `bgb.108.1.1.pending`.
- **Gesetzlicher Vertreter entscheidet über die Genehmigung**. Gegenstand `contract:K`. Ableitung `approval-by-representative` aus `bgb.108.1.1.pending`, `bgb.108.3.1.new-approval-authority`.
- **Anderer Teil hat ein Widerrufsrecht**. Gegenstand `contract:K`. Ableitung `withdrawal-available` aus `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.
- **Widerruf darf gegenüber dem Minderjährigen erklärt werden**. Gegenstand `contract:K`. Ableitung `withdrawal-to-minor` aus `bgb.109.1.2.minor-recipient`, `bgb.109.1.1.withdrawal-right`, `bgb.109.2.1.known-minority`, `bgb.109.2.1.known-lack`.

### YDT · t=10

Die Zweifel betreffen eine Einzelermächtigung, und die Person erklärt eine Aufhebung.

Geschäftsfähigkeit bei Abgabe und Folgen für das ausgewählte einseitige Rechtsgeschäft. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Arbeitsermächtigung „V“ bei t=2
- **Lean-Nachweise zu den Fall-Erwartungen** · `authorityCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Ermächtigung wirksam erteilt** (Ereignis t=2, Wirkung ab t=2). Gegenstand `authorization:E113`. Ableitung `113.grant` aus `bgb.113.1.1.employment-authority`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `unilateral:K`. Ableitung `invalid-unilateral-no-consent` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`, `bgb.182.1.1.consent-recipients`, `bgb.183.1.prior-consent-and-revocation`, `bgb.111.1.missing-consent`, `bgb.111.2.written-proof-and-rejection`, `bgb.111.3.notification`.

### T0 · t=10

Derselbe Vertrag vor dem Bewirken der Leistungen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### T1 · t=20

Volljähriger Geschäftsunfähiger hat im Alltagsgeschäft mit geringwertigen Mitteln erfüllt. Beide Leistungen sind bewirkt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`, `timingAndScope`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Beschränkte Wirksamkeitsfiktion in Ansehung der bewirkten Leistungen** (Wirkung ab t=15). Gegenstand `contract:K`. Ableitung `daily-fiction-reciprocal` aus `bgb.105a.1.daily-low-means`, `bgb.105a.1.performance-fiction`, `bgb.105a.2.serious-danger`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.

### TP · t=20

Das Alltagsgeschäft birgt eine erhebliche Gefahr für die Person.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`, `exceptionNoConflict`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Leistungsfiktion wegen erheblicher Gefahr ausgeschlossen** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `daily-danger-excludes` aus `bgb.105a.1.daily-low-means`, `bgb.105a.2.serious-danger`.
- **Verdrängt** · `daily-fiction-reciprocal` durch `daily-danger-excludes`. § 105a Satz 2 nimmt die Fiktion aus, sobald erhebliche Gefahr belegt ist. `bgb.105a.2.serious-danger`

### TV · t=20

Das Alltagsgeschäft birgt eine erhebliche Gefahr für das Vermögen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`, `exceptionNoConflict`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Leistungsfiktion wegen erheblicher Gefahr ausgeschlossen** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `daily-danger-excludes` aus `bgb.105a.1.daily-low-means`, `bgb.105a.2.serious-danger`.
- **Verdrängt** · `daily-fiction-reciprocal` durch `daily-danger-excludes`. § 105a Satz 2 nimmt die Fiktion aus, sobald erhebliche Gefahr belegt ist. `bgb.105a.2.serious-danger`

### TD? · t=20

Erhebliche Gefahr für die Person ist nicht festgestellt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Offene Voraussetzungen** · Erhebliche Gefahr für die Person § 105a
- **Abhängige Ableitungen** · `daily-fiction-reciprocal` · `daily-danger-excludes`

### TL · t=20

Obwohl vereinbart, blieb die Gegenleistung ausdrücklich aus.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### TM · t=20

Bei gleichen Leistungsumständen beträgt das vollendete Lebensalter sechs.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-age` aus `bgb.104.1.under-seven`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### TG · t=20

Die Erfüllung mit geringwertigen Mitteln ist ausgeschlossen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### TG? · t=20

Erfüllbarkeit mit geringwertigen Mitteln offen.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Offene Voraussetzungen** · Mit geringwertigen Mitteln bewirkbar
- **Abhängige Ableitungen** · `daily-fiction-reciprocal`

### TØ · t=20

Eine Gegenleistung wurde ausdrücklich nicht vereinbart.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Geschäftsunfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `incapacity-lasting` aus `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-incapacity` aus `bgb.105.1.1.incapacity`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.
- **Beschränkte Wirksamkeitsfiktion in Ansehung der bewirkten Leistungen** (Wirkung ab t=12). Gegenstand `contract:K`. Ableitung `daily-fiction-single` aus `bgb.105a.1.daily-low-means`, `bgb.105a.1.performance-fiction`, `bgb.105a.2.serious-danger`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.

### T1052 · t=20

Volljährige Person war nur konkret bei Abgabe bewusstlos.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Leistung § 105a „Leistung P“ bei t=12 · Gegenleistung § 105a „Leistung G“ bei t=15
- **Lean-Nachweise zu den Fall-Erwartungen** · `dailyCasesChecked`
- **Volljährig**. Gegenstand `person:P`. Ableitung `adult` aus `bgb.2.1.adult`.
- **Unbeschränkte Geschäftsfähigkeit im erfassten Alters- und Zustandsmodell**. Gegenstand `person:P`. Ableitung `capacity-adult` aus `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Willenserklärung nichtig** (Wirkung ab t=10). Gegenstand `declaration:E`. Ableitung `declaration-void-unconscious` aus `bgb.105.2.1.unconscious`.
- **Im geprüften Geschäftsfähigkeitsausschnitt unwirksam** (Status im Modell ab t=10). Gegenstand `contract:K`. Ableitung `invalid-null-declaration` aus `bgb.105.1.1.incapacity`, `bgb.105.2.1.unconscious`, `bgb.105.2.1.temporary-disorder`.

### I · t=10

Belege für und gegen eine wirksame Einwilligung.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `boundaryCasesChecked`
- **Eingabeproblem** · Einwilligung Einwilligung: Ereignis, Abgabe t=5
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Offene Voraussetzungen** · Einwilligung Einwilligung: Ereignis, Abgabe t=5
- **Abhängige Ableitungen** · `prior-consent` · `consent-form` · `valid-after-prior-consent` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### M · t=10

Vertretungsbefugnis und Zugang des angeblichen Konsenses ungeklärt.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · Einwilligung „Einwilligung“ bei t=5 (Abgabe t=5, representative an actor)
- **Lean-Nachweise zu den Fall-Erwartungen** · `boundaryCasesChecked`
- **Außerhalb des Modells** · Vertretungsbefugnis, Zugang und Form der ausgewählten Transaktion selbst beurteilen.
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung des gesetzlichen Vertreters erforderlich**. Gegenstand `declaration:E`. Ableitung `consent-required` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Offene Voraussetzungen** · Einwilligung Einwilligung: erforderlicher wirksamer Zugang bei t=5 · Einwilligung Einwilligung: Befugnis des Erklärenden in der angegebenen Rolle
- **Abhängige Ableitungen** · `prior-consent` · `consent-form` · `valid-after-prior-consent` · `contract-pending` · `approval-by-representative` · `withdrawal-available` · `withdrawal-to-minor`

### Z · t=20

Bewusst fehlerhafte chronologische Vertragsakte.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10 · approves „Genehmigung“ bei t=15 (Abgabe t=15, representative an counterparty) · refuses „Verweigerung“ bei t=12 (Abgabe t=12, representative an counterparty)
- **Lean-Nachweise zu den Fall-Erwartungen** · `boundaryCasesChecked`
- **Eingabeproblem** · Vertragsereignisse brauchen eine ausdrücklich bestätigte, strikt aufsteigende Reihenfolge.

### P · t=10

Künstlicher Grenzfall: ein Vorteil samt ausdrücklich bezeichneter, abtrennbarer Zusatzpflicht.

Geschäftsfähigkeit bei Abgabe und Folgen für den ausgewählten Verpflichtungsvertrag. Profil `grundprofil` und Normenbestand `bgb-gii-xml-20261202-215508`.

- **Zeitangaben** · Abgabe „E“ bei t=10 · Vornahme oder Vertragsschluss „K“ bei t=10
- **Lean-Nachweise zu den Fall-Erwartungen** · `profilesDiffer`
- **Minderjährig**. Gegenstand `person:P`. Ableitung `minor` aus `bgb.2.1.adult`.
- **Beschränkt geschäftsfähig zum maßgeblichen Zeitpunkt**. Gegenstand `person:P`. Ableitung `capacity-limited` aus `bgb.106.1.limited`, `bgb.2.1.adult`, `bgb.104.1.under-seven`, `bgb.104.2.persistent-disorder`.
- **Einwilligung für diese Erklärung entbehrlich**. Gegenstand `declaration:E`. Ableitung `consent-not-needed-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
- **Im geprüften Geschäftsfähigkeitsausschnitt wirksam** (Wirkung ab t=10). Gegenstand `contract:K`. Ableitung `valid-advantage` aus `bgb.107.1.consent-required`, `bgb.106.1.limited`.
