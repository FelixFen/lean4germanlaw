import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.PartialAndThirdPartyPerformance

open PerformancePlaceAndTime (Case)
open PerformanceBreach (Occurrence Record)

abbrev noPartialPermission := "bgb.266.1.debtor-has-no-right-to-partial-performance"
abbrev thirdCanPerform := "bgb.267.1.1.third-can-effect-performance-when-not-personally-owed"
abbrev noDebtorConsent := "bgb.267.1.2.debtor-consent-not-required"
abbrev creditorMayReject := "bgb.267.2.1.creditor-may-reject-after-debtor-objection"

structure Tender where
  id : String
  obligation : CreditorDefault.Performance
  performer : String
  creditor : String
  evaluationTime : Tick
  deriving Repr

def Tender.scope (t : Tender) (c : Case) (source : String) : Guard := .all [
  c.scope source,
  .check "Leistungsangebot ist mit Gläubiger, Schuldverhältnis und Bezugszeit bezeichnet"
    (!t.id.isEmpty && !t.performer.isEmpty && t.obligation == c.key && t.creditor == c.key.creditor &&
      c.created.atTime ≤ t.evaluationTime && t.evaluationTime ≤ c.asOf)]

inductive Extent where
  | entire (legalUnitComplete : Evidence)
  | incomplete (legalUnitIncomplete : Evidence)
  | unknown | disputed
  deriving Repr

structure PartialTender where
  matter : Case
  considered : Tender
  extent : Extent := .unknown
  statutoryDefaultApplicable : Evidence := .unknown
  deriving Repr

def PartialTender.noRight (f : PartialTender) : Guard :=
  let src := noPartialPermission
  .all [f.considered.scope f.matter src,
    .check "Teilleistung wird durch den Schuldner dieses Schuldverhältnisses geprüft"
      (f.considered.performer == f.matter.key.debtor),
    .fact "Eine für diese Leistung geltende abweichende Berechtigung ist rechtlich ausgeschlossen"
      f.statutoryDefaultApplicable [src],
    match f.extent with
    | .entire complete => .fact "Die rechtlich geschuldete Einheit wird nur teilweise erfüllt"
        (absentEvidence complete) [src]
    | .incomplete incomplete => .fact "Genau eine rechtlich geschuldete Einheit wird nur teilweise erfüllt"
        incomplete [src]
    | .unknown => .fact "Abgrenzung der fälligen Leistungseinheit und Umfang des Angebots sind offen"
        .unknown [src]
    | .disputed => .fact "Abgrenzung der geschuldeten Leistungseinheit ist streitig" .disputed [src]]

private def finding (id : String) (obligation : CreditorDefault.Performance) (outcome : String)
    (sources : List String) (guard : Guard) (atTime : Tick) : Branch String :=
  ⟨"partial-and-third-party-performance-" ++ id,sources,obligation.subject,outcome,guard,
    if guard.established then some atTime else none⟩

def PartialTender.rule (f : PartialTender) : Branch String :=
  finding "no-right-to-require-creditor-to-accept-a-partial-performance"
    f.matter.key "Der Schuldner ist zu der konkret geprüften Teilleistung nicht berechtigt."
    [noPartialPermission] f.noRight f.considered.evaluationTime

structure DebtorObjection where
  obligation : CreditorDefault.Performance
  tender : String
  personObjecting : String
  affectedCreditor : String
  effective : Occurrence
  legallyEffectiveAtTender : Evidence := .unknown
  deriving Repr

structure Effectuation where
  obligation : CreditorDefault.Performance
  tender : String
  effectedBy : String
  creditedTo : String
  performance : Occurrence
  meetsLegalConditionsOfActualPerformance : Evidence := .unknown
  deriving Repr

structure ThirdTender where
  matter : Case
  considered : Tender
  indeedThirdPartyForThisObligation : Evidence := .unknown
  debtRequiresPersonalPerformanceAtTender : Evidence := .unknown
  debtorActuallyConsented : Evidence := .unknown
  debtorObjection : Record DebtorObjection := {}
  completed : Record Effectuation := {}
  deriving Repr

def ThirdTender.canPerform (f : ThirdTender) : Guard := .all [
  f.considered.scope f.matter thirdCanPerform,
  .check "Drittleistender ist vom Schuldner und vom Gläubiger verschieden"
    (f.considered.performer != f.matter.key.debtor && f.considered.performer != f.matter.key.creditor),
  .fact "Teilnahme erfolgt als Dritter an der Leistung für gerade diese fremde Verbindlichkeit"
    f.indeedThirdPartyForThisObligation [thirdCanPerform],
  .deny (.fact "Die Leistung ist vom Schuldner persönlich zu erbringen"
    f.debtRequiresPersonalPerformanceAtTender [thirdCanPerform])]

def ThirdTender.objection (f : ThirdTender) : Guard :=
  f.debtorObjection.guard "Rechtlich einschlägiger Widerspruch des Schuldners" [creditorMayReject] fun e =>
    .all [
      .check "Widerspruch betrifft vom zugehörigen Schuldner aus genau diese Leistung gegenüber diesem Gläubiger"
        (e.obligation == f.matter.key && e.tender == f.considered.id &&
          e.personObjecting == f.matter.key.debtor && e.affectedCreditor == f.considered.creditor),
      .check "Widerspruch setzt frühestens bei Entstehung der Verpflichtung ein"
        (f.matter.created.atTime ≤ e.effective.atTime),
      e.effective.observed f.considered.evaluationTime "Widerspruch war spätestens im geprüften Leistungszeitpunkt wirksam" [creditorMayReject],
      .fact "Der Widerspruch ist für dieses Angebot rechtlich wirksam"
        e.legallyEffectiveAtTender [creditorMayReject]]

def ThirdTender.actualPerformance (f : ThirdTender) : Guard := .all [f.canPerform,
  f.completed.guard "Tatsächliche Bewirkung der Leistung durch diesen Dritten" [thirdCanPerform] fun e =>
    .all [
      .check "Bewirkte Leistung ist dieser Verbindlichkeit, dem Dritten und dem Gläubiger zugeordnet"
        (e.obligation == f.matter.key && e.tender == f.considered.id &&
          e.effectedBy == f.considered.performer && e.creditedTo == f.considered.creditor),
      e.performance.observed f.matter.asOf "Tatsächliche Bewirkung liegt spätestens am Bewertungszeitpunkt" [thirdCanPerform],
      .check "Ausgeführte Leistung und geprüfte persönliche Leistungspflicht beziehen sich auf dieselbe Zeit"
        (e.performance.atTime == f.considered.evaluationTime),
      .fact "Die tatsächlich bewirkte Leistung genügt den sonstigen rechtlichen Voraussetzungen für diese Leistung"
        e.meetsLegalConditionsOfActualPerformance [thirdCanPerform]]]

def ThirdTender.rules (f : ThirdTender) : List (Branch String) :=
  let point := f.considered.evaluationTime
  let g := f.canPerform
  let key := f.matter.key
  [finding "third-party-performance-possible" key
     "Der Dritte kann diese Leistung im geprüften Umfang bewirken, weil sie vom Schuldner nicht persönlich geschuldet wird."
     [thirdCanPerform] g point,
   finding "debtor-consent-not-required" key
     "Für die Drittleistung ist die Einwilligung des Schuldners entbehrlich."
     [noDebtorConsent,thirdCanPerform] g point,
   finding "debtor-did-not-consent-and-this-does-not-prevent-performance" key
     "Die Einwilligung fehlt nachweislich und ist für diesen Drittleistungsweg entbehrlich."
     [noDebtorConsent] (.all [g,.deny (.fact "Einwilligung des Schuldners zu dieser Leistung liegt vor"
       f.debtorActuallyConsented [noDebtorConsent])]) point,
   finding "creditor-may-reject-after-debtor-objection" key
     "Der Gläubiger ist wegen des belegten Widerspruchs berechtigt, die Drittleistung abzulehnen."
     [creditorMayReject,thirdCanPerform] (.all [g,f.objection]) point,
   finding "third-actually-effected-performance" key
     "Der Dritte hat diese Leistung nach den eigenständig belegten Durchführungsvoraussetzungen tatsächlich bewirkt."
     [thirdCanPerform] f.actualPerformance point]

namespace Examples

open PerformanceBreach.Examples (recorded absentRecord occurred)

def key : CreditorDefault.Performance := ⟨"Lieferverhältnis","Leistung R6","Achtzig versprochene Kisten","Bernd","Laura"⟩
def obligation : Case := ⟨key,occurred "Verbindlichkeit entstanden" 11,68,.yes,.yes⟩
def tender : Tender := ⟨"Leistungsangebot O7",key,key.debtor,key.creditor,42⟩
def partialOffer : PartialTender := ⟨obligation,tender,.incomplete .yes,.yes⟩
def third : ThirdTender := ⟨obligation,{ tender with performer := "Paul" },.yes,.no,.no,absentRecord,absentRecord⟩
def veto : DebtorObjection := ⟨key,tender.id,key.debtor,key.creditor,occurred "Widerspruch war wirksam" 35,.yes⟩
def performed : Effectuation := ⟨key,tender.id,"Paul",key.creditor,occurred "Leistung bewirkt" 42,.yes⟩

private def supported (findings : List (Branch String)) (id : String) (v : Bool := true) : Bool :=
  findings.any (fun f => f.id == "partial-and-third-party-performance-" ++ id && f.guard.established v)

theorem partialPerformanceMustBeComparedToTheDueUnit :
  partialOffer.rule.supported ∧
  ({ partialOffer with extent := .entire .yes } : PartialTender).noRight.established false ∧
  ({ partialOffer with statutoryDefaultApplicable := .no } : PartialTender).noRight.established false ∧
  ({ partialOffer with extent := .disputed } : PartialTender).noRight.gaps.any (·.evidence == .disputed) := by decide

theorem thirdPartyAbilityDoesNotDependOnDebtorConsent :
  third.canPerform.established ∧ supported third.rules "debtor-consent-not-required" ∧
  supported third.rules "debtor-did-not-consent-and-this-does-not-prevent-performance" ∧
  supported ({ third with debtorActuallyConsented := .unknown } : ThirdTender).rules "debtor-consent-not-required" ∧
  ({ third with debtRequiresPersonalPerformanceAtTender := .yes } : ThirdTender).canPerform.established false ∧
  !({ third with debtRequiresPersonalPerformanceAtTender := .unknown } : ThirdTender).canPerform.established := by decide

theorem timelyDebtorObjectionPermitsRejectionAndLeavesActualReceiptToEvidence :
  supported ({ third with debtorObjection := recorded veto } : ThirdTender).rules "creditor-may-reject-after-debtor-objection" ∧
  supported ({ third with debtorObjection := recorded veto, completed := recorded performed } : ThirdTender).rules
    "third-actually-effected-performance" ∧ third.actualPerformance.established false ∧
  supported ({ third with debtorObjection := recorded { veto with effective := occurred "Später widersprochen" 44 } } :
    ThirdTender).rules "creditor-may-reject-after-debtor-objection" false ∧
  supported ({ third with debtorObjection := recorded { veto with personObjecting := "Andere Person" } } :
    ThirdTender).rules "creditor-may-reject-after-debtor-objection" false ∧
  !supported ({ third with debtorObjection := {} } : ThirdTender).rules "creditor-may-reject-after-debtor-objection" false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"partial-and-third-party-performance-" ++ id,description,findings,some obligation.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "partial" "Von einer einheitlich geschuldeten Lieferung von achtzig Kisten bietet der Schuldner nur vierzig an. Die gesetzliche Grundregel gilt."
    [partialOffer.rule],
  demo "entire-due-unit" "Geprüft ist eine vollständige eigenständig geschuldete Teillieferung im vereinbarten Lieferplan."
    [({ partialOffer with extent := .entire .yes } : PartialTender).rule],
  demo "extent-disputed" "Die Akte stellt offen, ob das Angebot eine einheitliche geschuldete Leistung nur zum Teil abdeckt."
    [({ partialOffer with extent := .disputed } : PartialTender).rule],
  demo "third-without-consent" "Ein Dritter bietet die nicht persönlich geschuldete Leistung an. Der Schuldner hat nicht eingewilligt und nicht widersprochen."
    third.rules,
  demo "personal-performance" "Nach dem Inhalt der Verbindlichkeit muss gerade der Schuldner persönlich leisten."
    ({ third with debtRequiresPersonalPerformanceAtTender := .yes } : ThirdTender).rules,
  demo "personal-duty-open" "Die Art der geschuldeten Leistung lässt die Bindung an die Person des Schuldners offen."
    ({ third with debtRequiresPersonalPerformanceAtTender := .unknown } : ThirdTender).rules,
  demo "objection-then-creditor-accepts" "Trotz rechtzeitigem Widerspruch nahm der Gläubiger die Leistung mit verbleibender Wahlfreiheit an. Die tatsächliche Bewirkung ist belegt."
    ({ third with debtorObjection := recorded veto, completed := recorded performed } : ThirdTender).rules,
  demo "later-objection" "Die zum früheren Leistungszeitpunkt belegte Verneinung eines Widerspruchs wird durch einen erst später wirksamen Widerspruch nicht verändert."
    ({ third with debtorObjection := recorded { veto with effective := occurred "Später wirksamer Widerspruch" 44 } } : ThirdTender).rules,
  demo "unknown-objection" "Ein Widerspruch ist weder festgestellt noch ausgeschlossen. Die Möglichkeit der Drittleistung kann eigenständig geprüft werden."
    ({ third with debtorObjection := {} } : ThirdTender).rules]

end Examples

def package : Package := ⟨"partial-and-third-party-performance",
  "Teilleistung und Leistung durch Dritte (§§ 266–267 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PartialAndThirdPartyPerformance
