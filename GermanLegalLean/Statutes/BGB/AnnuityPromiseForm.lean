import GermanLegalLean.Statutes.BGB.AnnuityPeriods
import GermanLegalLean.Statutes.BGB.ContractObligations
import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.AnnuityPromiseForm

open AnnuityPeriods (AnnuityKey)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)

abbrev writingSource := "bgb.761.0.1.written-issuance-required-for-the-annuity-promise"
abbrev specialSource := "bgb.761.0.1.other-prescribed-form-takes-priority"
abbrev maintenanceSource := "bgb.761.0.2.no-electronic-form-for-family-maintenance"

structure PromiseKey where
  annuity : AnnuityKey
  contract : String
  declaration : String
  part : String
  deriving BEq, Repr

def PromiseKey.subject (k : PromiseKey) : String :=
  k.annuity.entitlement ++ " · " ++ k.annuity.debtor ++ " → " ++ k.annuity.creditor ++ " · " ++ k.part

def PromiseKey.identified (k : PromiseKey) : Guard := .check
  "Der konkret versprochene Rentenanteil, Vertrag, Erklärung, Aussteller und Berechtigter sind eindeutig bezeichnet"
  (![k.annuity.entitlement,k.annuity.debtor,k.annuity.creditor,k.contract,k.declaration,k.part].any String.isEmpty &&
    k.annuity.debtor != k.annuity.creditor)

structure Promise where
  key : PromiseKey
  issued : Occurrence
  concluded : Occurrence
  asOf : Tick
  theContractPromisesThisLifeAnnuity : Evidence := .unknown
  contractOtherwiseFormedForThisPart : Evidence := .unknown
  promiseAlreadyIssuedAtSameMark : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Promise.scope (p : Promise) : Guard := .all [
  p.key.identified,
  .check "Das beobachtete Vertragsereignis gehört zum geprüften Einzelvertrag"
    (p.key.contract == p.concluded.name && !p.issued.name.isEmpty),
  p.issued.observed p.asOf "Die konkrete formbedürftige Erklärung des Rentenversprechenden ist abgegeben" [writingSource],
  p.concluded.observed p.asOf "Das konkrete Vertragsereignis ist beobachtet" [writingSource],
  if p.issued.name == p.concluded.name && p.issued.atTime == p.concluded.atTime then .top
  else ordered writingSource "Das Rentenversprechen ist Teil der tatsächlich bei Vertragsschluss gebundenen Erklärung"
    p.issued p.concluded p.promiseAlreadyIssuedAtSameMark,
  fact writingSource "Dieser Vertragsausschnitt ist ein Versprechen einer Leibrente" p.theContractPromisesThisLifeAnnuity,
  fact writingSource "Die weiteren Voraussetzungen für den Abschluss im geprüften Vertragsausschnitt sind festgestellt"
    p.contractOtherwiseFormedForThisPart,
  fact writingSource "Der gepinnte Rechtsstand ist im konkreten Prüfungszeitraum anwendbar" p.pinnedLawApplies]

structure MaintenancePurpose where
  promise : PromiseKey
  reviewedAt : Tick
  servesFamilyMaintenanceInThisPart : Evidence := .unknown
  deriving Repr

def MaintenancePurpose.excludesElectronic (f : MaintenancePurpose) (p : Promise) : Guard :=
  if f.promise != p.key || f.reviewedAt != p.concluded.atTime then
    gap maintenanceSource "Familienrechtlicher Unterhaltszweck muss für genau den Rentenausschnitt bei Vertragsschluss geprüft sein"
  else fact maintenanceSource "Gerade dieser Teil des Rentenversprechens dient der Gewährung familienrechtlichen Unterhalts"
    f.servesFamilyMaintenanceInThisPart

inductive HigherStandard where
  | giftPromise518 (proof : GiftAgreementAndForm.GiftPromise) (review : GiftAgreementAndForm.Review)
  | landContract311b (proof : ContractObligations.LandFacts) (appliesToThisPromisedPart : Evidence)
  | preDivorceSupport1585c (separationFile : String) (subjectConfirmedAsPartOfAgreementAboutPostDivorceSupport : Evidence)
      (concludedBeforeLegalFinalityOfDivorce : Evidence)
  | separatelyRequired (citation : String) (kind : Form.FormKind) (standardAppliesHere : Evidence)
  deriving Repr

def HigherStandard.heading : HigherStandard → String
  | .giftPromise518 .. => "notarielle Beurkundung des schenkweisen Versprechens nach § 518"
  | .landContract311b .. => "notarielle Beurkundung des konkreten Grundstücksvertrags nach § 311b Abs. 1"
  | .preDivorceSupport1585c .. => "notarielle Form der bezeichneten Vereinbarung nach § 1585c"
  | .separatelyRequired citation .. => "rechtlich geprüfte besondere Form nach " ++ citation

def HigherStandard.bound (s : HigherStandard) (p : Promise) : Guard :=
  match s with
  | .giftPromise518 g r =>
    if g.ref.transaction != p.key.contract || g.ref.donor != p.key.annuity.debtor ||
        g.ref.donee != p.key.annuity.creditor || g.ref.subject != p.key.part || g.declaration != p.key.declaration ||
        (g.concluded.when?.bind AvoidanceGrounds.Moment.tick?) != some p.concluded.atTime ||
        r.asOf.tick? != some p.asOf then
      gap specialSource "Schenkungsakte muss gerade dieses Rentenversprechen und seinen einzelnen Gegenstand bezeichnen"
    else .all [
      g.scope r,
      .check "Diese konkrete Leibrente ist als schenkweises Leistungsversprechen erfasst" (g.kind == .giftPromise)]
  | .landContract311b l e =>
    if l.contract.name != p.concluded.name || l.contract.atTime != p.concluded.atTime || l.asOf != p.asOf then
      gap specialSource "Grundstücksakte betrifft den tatsächlich geprüften Vertrag und seinen maßgeblichen Zeitpunkt"
    else .all [l.landScope,
      fact specialSource "Die notarielle Formpflicht des Grundstücksvertrags erfasst gerade diesen Rentenanteil" e]
  | .preDivorceSupport1585c affair maintenance before =>
    .all [.check "Familienrechtliche Vereinbarung und Scheidungsakte sind konkret bezeichnet" !affair.isEmpty,
      fact specialSource "Gerade dieser Rententeil ist eine Vereinbarung zum Unterhalt nach der Scheidung im Sinne von § 1585c" maintenance,
      fact specialSource "Die konkret beurteilte Vereinbarung ist vor der Rechtskraft der Scheidung geschlossen" before]
  | .separatelyRequired citation _ assessed =>
    .all [.check "Die gesondert zugeordnete Formvorschrift ist konkret bezeichnet" !citation.isEmpty,
      fact specialSource "Diese andere gesetzliche Form ist für genau diesen Rentenausschnitt vorgeschrieben" assessed]

inductive GoverningForm where
  | statutoryWriting (noOtherFormIsPrescribedForThisPart : Evidence)
  | higher (promise : PromiseKey) (rule : HigherStandard)
  | unknown | disputed
  deriving Repr

inductive IssuingMethod where
  | paper (signed : Form.DeclarationFacts)
  | qualifiedElectronic (signed : Form.DeclarationFacts)
  | publiclyAuthenticatedAsWriting (facts : Form.Facts)
      (thisElectronicAuthenticationRemainsLegallyAvailable : Evidence)
  | notarized (recorded : Form.Facts)
  | textOnly (facts : Form.Facts)
  | unwritten (onlyOral : Evidence)
  | otherStatutoryMethod (facts : Form.Facts)
  | unknown | disputed
  deriving Repr

structure Instrument where
  promise : PromiseKey
  document : String
  verifiedAtConclusion : Tick
  legallyCapturesThisExactPromisorDeclaration : Evidence := .unknown
  method : IssuingMethod
  deriving Repr

def Instrument.applies (i : Instrument) (p : Promise) : Guard :=
  if i.promise != p.key || i.verifiedAtConclusion != p.concluded.atTime || i.document.isEmpty then
    gap writingSource "Die Formakte muss dasselbe Versprechen, denselben Ausschnitt und den Vertragsschluss bezeichnen"
  else fact writingSource "Die konkret bezeichnete Akte gehört zur maßgeblichen Form exakt dieser Erklärung des Rentenversprechenden"
    i.legallyCapturesThisExactPromisorDeclaration

def notarialAtConclusion (f : Form.Facts) (p : Promise) : Guard :=
  let sequenceSource := "bgb.128.1.sequential-notarial-records"
  let timely : Guard := match f.offerRecordedAt,f.acceptanceRecordedAt with
    | some application,some acceptance =>
      .check "Beide gesonderten Beurkundungen liegen beim Vertragsschluss vor"
        (application ≤ p.concluded.atTime && acceptance ≤ p.concluded.atTime)
    | _,_ => gap sequenceSource "Die Daten der beiden Beurkundungen müssen zum konkreten Vertragsschluss feststehen"
  .any [
    fact "bgb.126.5.1.notarial-replacement" "Die konkret erfassten Erklärungen waren bei Vertragsschluss gemeinsam notariell beurkundet"
      f.jointNotarialRecording,
    .all [Form.sequentialNotarization f,timely],
    Form.courtSettlementSubstitution f]

def Instrument.written (i : Instrument) (p : Promise) (purpose : MaintenancePurpose) : Guard :=
  let form := match i.method with
  | .paper signed => Form.signedPaper "Rentenversprechender" signed
  | .qualifiedElectronic signed =>
    .all [.deny (purpose.excludesElectronic p),Form.qualifiedElectronic "Rentenversprechender" signed]
  | .publiclyAuthenticatedAsWriting facts allowed =>
    .all [
      .check "Schriftformgleichwertig beglaubigt wurde die genau erforderliche einzelne Erklärung"
        (!facts.declarations.isContract),
      Form.authenticatedEquivalentWriting facts,
      fact maintenanceSource "Die qualifizierte Beglaubigung als eigener Schriftformweg ist für den konkreten Rentenanteil rechtlich zulässig"
        allowed]
  | .notarized recorded => notarialAtConclusion recorded p
  | .textOnly _ => fact writingSource "Nur die Textform der Rentenerklärung ist bestätigt" .no
  | .unwritten confirmed => .deny (fact writingSource "Die Erklärung wurde ausschließlich mündlich erteilt" confirmed)
  | .otherStatutoryMethod _ => gap writingSource "Formwirkung des besonderen Wegs für die gesetzlich erforderliche Schriftform"
  | .unknown => gap writingSource "Tatsächliche Art der Form der konkreten Rentenerklärung"
  | .disputed => fact writingSource "Art der konkreten Rentenerklärung ist streitig" .disputed
  .all [i.applies p,form]

def Instrument.otherForm (i : Instrument) (p : Promise) (rule : HigherStandard)
    (purpose : MaintenancePurpose) : Guard :=
  let proof := match rule with
  | .giftPromise518 .. =>
    match i.method with
    | .notarized r => notarialAtConclusion r p
    | .unknown => gap specialSource "Notarielle Form des genau bezeichneten schenkweisen Versprechens"
    | .disputed => fact specialSource "Form des schenkweisen Versprechens ist streitig" .disputed
    | _ => .bottom
  | .landContract311b .. | .preDivorceSupport1585c .. =>
    match i.method with
    | .notarized r => .all [
      .check "Der Formbefund erfasst den ganzen konkret beurkundungsbedürftigen Vertrag" r.declarations.isContract,
      notarialAtConclusion r p]
    | .unknown => gap specialSource "Beurkundung des genau bezeichneten gesamten Vertrags"
    | .disputed => fact specialSource "Notarielle Form dieses Vertrags ist streitig" .disputed
    | _ => .bottom
  | .separatelyRequired _ kind _ =>
    match kind with
    | .written => i.written p purpose
    | _ =>
      match i.method with
      | .notarized f | .otherStatutoryMethod f | .textOnly f =>
        .all [
          if kind == .electronic then .deny (purpose.excludesElectronic p) else .top,
          if kind == .notarial then notarialAtConclusion f p
          else Form.normForm ⟨i.document,kind,.statutory,.yes,.unknown,f⟩]
      | .qualifiedElectronic signed =>
        .all [.check "Die besondere gesetzliche Form ist elektronische Form" (kind == .electronic),
          .deny (purpose.excludesElectronic p),Form.qualifiedElectronic "Rentenversprechender" signed]
      | _ => gap specialSource "Genaue Erfüllung des eigenständig vorgeschriebenen anderen Formstandards"
  .all [i.applies p,proof]

structure Review where
  promise : Promise
  governing : GoverningForm
  maintenance : MaintenancePurpose
  instrument : Instrument
  lawfullyCompleteRecordAtConclusion : Evidence := .unknown
  deriving Repr

def Review.standardWriting (r : Review) : Guard :=
  .all [r.promise.scope,
    match r.governing with
    | .statutoryWriting confirmed =>
      fact writingSource "Eine andere gesetzlich vorgeschriebene Form ist für diesen Rentenanteil nach Prüfung ausgeschlossen" confirmed
    | .higher k h =>
      if k != r.promise.key then gap specialSource "Der abweichende gesetzliche Formweg ist noch nicht diesem Rentenversprechen zugeordnet"
      else if (h.bound r.promise).established then .bottom
      else gap specialSource "Anwendbarkeit der möglicherweise stattdessen maßgeblichen gesetzlichen Form ist zu klären"
    | .unknown => gap writingSource "Vorrang eines anderen gesetzlich vorgeschriebenen Formstandards ist geklärt"
    | .disputed => fact specialSource "Anwendbarer gesetzlicher Formstandard ist streitig" .disputed]

def Review.specialStandard (r : Review) : Guard :=
  .all [r.promise.scope,
    match r.governing with
    | .higher key rule =>
      if key != r.promise.key then gap specialSource "Andere Formvorschrift muss dem konkreten Rententeil zugeordnet sein"
      else rule.bound r.promise
    | .statutoryWriting confirmed =>
      if confirmed == .no then gap specialSource "Die im Grundsatz feststehende andere Formvorschrift ist konkret zuzuordnen"
      else .deny (fact specialSource "Keine andere vorgeschriebene Form für diesen Rententeil" confirmed)
    | .unknown => gap specialSource "Konkrete andere gesetzliche Formvorschrift ist für diesen Vertrag noch nicht bestimmt"
    | .disputed => fact specialSource "Die maßgebliche andere Formvorschrift ist streitig" .disputed]

def Review.formedInDueForm (r : Review) : Guard :=
  match r.governing with
  | .higher _ formal => .all [r.specialStandard,r.instrument.otherForm r.promise formal r.maintenance]
  | _ => .all [r.standardWriting,r.instrument.written r.promise r.maintenance]

def Review.defectAtConclusion (r : Review) : Guard :=
  .all [
    .any [r.standardWriting,r.specialStandard],
    r.instrument.applies r.promise,
    fact writingSource "Aktenprüfung erfasst alle für diesen Rentenanteil geltenden Formwege beim Vertragsschluss"
      (if r.lawfullyCompleteRecordAtConclusion == .no then .unknown else r.lawfullyCompleteRecordAtConclusion),
    .deny r.formedInDueForm]

def Review.electronicExclusion (r : Review) : Guard :=
  .all [r.promise.scope,r.maintenance.excludesElectronic r.promise]

private def issue (p : Promise) (id : String) (sources : List String) (text : String) (guard : Guard) :
    Branch String :=
  ⟨id,sources,p.key.subject,text,guard,if guard.established then some p.concluded.atTime else none⟩

def Review.findings (r : Review) : List (Branch String) :=
  let p := r.promise
  let specific := match r.governing with | .higher _ form => form.heading | _ => "andere gesetzliche Form"
  [issue p "761-written-issuance-of-the-exact-promise" [writingSource]
     "Die Erteilung des bezeichneten Rentenversprechens unterliegt der gesetzlichen Schriftform."
     r.standardWriting,
   issue p "761-identified-other-statutory-form" [specialSource]
     ("Für diesen genau geprüften Vertrag gilt " ++ specific ++ ".")
     r.specialStandard,
   issue p "761-family-maintenance-excludes-electronic-issuance" [maintenanceSource]
     "Für den konkret dem familienrechtlichen Unterhalt dienenden Rententeil ist die Erteilung in elektronischer Form ausgeschlossen."
     r.electronicExclusion,
   issue p "761-actual-issuance-complies-with-the-applicable-form" [writingSource,specialSource]
     "Die konkrete Erklärung beziehungsweise der von der besonderen Vorschrift erfasste Vertrag hält die bei Vertragsschluss geltende Form ein."
     r.formedInDueForm,
   issue p "761-defective-form-at-conclusion" [writingSource,"bgb.125.1.statutory-form-invalidity"]
     "Der Vertrag ist im geprüften Ausschnitt wegen des festgestellten Formmangels bei Vertragsschluss nichtig. Eine mögliche spätere Heilung ist eigenständig zu prüfen."
     r.defectAtConclusion]

end GermanLegalLean.BGB.AnnuityPromiseForm
