import GermanLegalLean.Statutes.HGB.Books238

namespace GermanLegalLean.HGB.Books239

abbrev languageSource := "hgb.239.1.1.use-living-language"
abbrev symbolsSource := "hgb.239.1.2.unambiguous-symbols"
abbrev entrySource := "hgb.239.2.1.complete-accurate-timely-ordered"
abbrev originalSource := "hgb.239.3.1.preserve-original-content"
abbrev changeSource := "hgb.239.3.2.distinguish-original-from-later-change"
abbrev mediaSource := "hgb.239.4.1.proper-file-and-media-records"
abbrev availabilitySource := "hgb.239.4.2.data-available-and-readable"
abbrev correspondingSource := "hgb.239.4.3.same-standards-for-alternative-form"

inductive Medium where
  | book | orderedVouchers | dataCarrier | unresolved
  deriving Repr

structure Record where
  id : String
  businessId : String
  medium : Medium
  livingLanguage : Evidence
  symbolsUnambiguousWhenUsed : Evidence
  complete : Evidence
  accurate : Evidence
  timely : Evidence
  ordered : Evidence
  originalRemainsDeterminate : Evidence
  laterChangeClearlyIdentifiable : Evidence
  mediumAndProcedureProper : Evidence
  availableThroughoutRetention : Evidence
  alwaysReadableInReasonableTime : Evidence
  deriving Repr

def Record.scope (r : Record) (m : Books238.Merchant) (source : String) : Guard := .all [
  m.inScope source,
  .check "Das Buch oder die sonstige erforderliche Aufzeichnung gehört zum Betrieb"
    (!r.id.isEmpty && r.businessId == m.operation.business.id)]

def Record.usesLivingLanguage (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m languageSource,
  .fact "Die Aufzeichnung bedient sich einer lebenden Sprache" r.livingLanguage [languageSource]]

def Record.symbolsClear (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m symbolsSource,
  .fact "Die verwendeten Abkürzungen, Ziffern, Buchstaben und Symbole sind im Einzelfall eindeutig"
    r.symbolsUnambiguousWhenUsed [symbolsSource]]

def Record.entriesProper (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m entrySource,
  .fact "Vollständigkeit der Eintragungen" r.complete [entrySource],
  .fact "Richtigkeit der Eintragungen" r.accurate [entrySource],
  .fact "Zeitgerechte Erfassung" r.timely [entrySource],
  .fact "Geordnete Vornahme" r.ordered [entrySource]]

def Record.originalPreserved (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m originalSource,
  .fact "Der ursprüngliche Inhalt bleibt bei Veränderungen feststellbar"
    r.originalRemainsDeterminate [originalSource]]

def Record.changeDistinguishable (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m changeSource,
  .fact "Ursprüngliche Angaben und spätere Veränderungen sind eindeutig zu unterscheiden"
    r.laterChangeClearlyIdentifiable [changeSource]]

def Record.alternativeFormAllowed (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m mediaSource,
  match r.medium with
  | .orderedVouchers | .dataCarrier => .top
  | .book => .bottom
  | .unresolved => .fact "Die Art der Aufzeichnung steht fest" .unknown [mediaSource],
  .fact "Vorgesehene Aufzeichnungsform und Verfahren entsprechen den Grundsätzen ordnungsmäßiger Buchführung"
    r.mediumAndProcedureProper [mediaSource]]

def Record.electronicAccessible (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.scope m availabilitySource,
  match r.medium with
  | .dataCarrier => .top
  | .book | .orderedVouchers => .bottom
  | .unresolved => .fact "Es steht fest, ob die Daten auf einem Datenträger geführt werden" .unknown [availabilitySource],
  .fact "Daten sind während der gesamten gesetzlichen Aufbewahrungsfrist verfügbar"
    r.availableThroughoutRetention [availabilitySource],
  .fact "Daten können jederzeit innerhalb angemessener Frist lesbar gemacht werden"
    r.alwaysReadableInReasonableTime [availabilitySource]]

def Record.alternativeMeetsCorrespondingRules (r : Record) (m : Books238.Merchant) : Guard := .all [
  r.alternativeFormAllowed m,
  r.usesLivingLanguage m,
  r.symbolsClear m,
  r.entriesProper m,
  r.originalPreserved m,
  r.changeDistinguishable m,
  match r.medium with
  | .dataCarrier => r.electronicAccessible m
  | _ => .top]

end GermanLegalLean.HGB.Books239
