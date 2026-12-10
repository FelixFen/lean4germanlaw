import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelDefects

open PackageTravelContracts (Trip ServiceFile fact gap)
open PackageTravelChangeEvidence (Booking)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev supplySource := "bgb.651i.1.1.organiser-owes-package-free-of-defects"
abbrev agreedSource := "bgb.651i.2.1.conformity-to-agreed-characteristics"
abbrev purposeSource := "bgb.651i.2.2.1.suitability-for-the-contractually-assumed-purpose"
abbrev ordinarySource := "bgb.651i.2.2.2.suitable-for-ordinary-use-with-usual-expected-quality"
abbrev performanceSource := "bgb.651i.2.3.missing-or-unreasonably-delayed-travel-service"
abbrev remediesSource := "bgb.651i.3.1.defect-opens-further-remedies-under-their-own-conditions"

def supplyWithoutDefectsOwed (b : Booking) (t : Trip) : Guard := b.applies t

private def contractServices (b : Booking) (t : Trip) : ServiceFile :=
  match b.basis with
  | .ordinary _ bundle _ => bundle.file
  | .linked process _ => process.bundle t

structure ServiceScope where
  contract : String
  service : String
  examinedIssue : String
  performanceOwedForThisTripAndThisInstance : Evidence := .unknown
  deriving Repr

def ServiceScope.bound (s : ServiceScope) (b : Booking) (t : Trip) (source : String) : Guard :=
  let services := contractServices b t
  .all [
    b.applies t,
    .check "Anspruch und Leistungsposition bezeichnen genau diesen Vertrag und die geprüfte Leistungsfrage"
      (s.contract == b.contractId && !s.service.isEmpty && !s.examinedIssue.isEmpty),
    .any (services.items.map (fun confirmed => .all [
      .check "Die Leistung ist innerhalb der vertraglichen Zusammenstellung konkret bestimmt" (confirmed.id == s.service),
      confirmed.independent t]) ++ [
      fact source "Weitere Position mit der Bezeichnung dieser Reiseleistung ist in der Vertragsakte enthalten"
        (absentEvidence services.completeForTheLegalQuestion)]),
    fact source "Die konkrete Leistungsinstanz und der geprüfte Vertragsaspekt sind für diese Reise geschuldet"
      s.performanceOwedForThisTripAndThisInstance]

inductive CharacteristicStandard where
  | agreed (term : String) (bindingForThisAspect : Evidence) (conformsToTerm : Evidence)
  | contractualPurpose (purpose : String) (noAgreedQualityForThisAspect : Evidence)
      (purposeIsAssumedByTheContract : Evidence) (suitable : Evidence)
  | ordinaryUse (noAgreedQualityForThisAspect : Evidence) (noAssumedContractualPurposeForThisAspect : Evidence)
      (suitableForOrdinaryUse : Evidence) (qualityUsualForPackageOfThatKind : Evidence) (travellerMayExpectSuchQuality : Evidence)
  | unknown | disputed
  deriving Repr

def CharacteristicStandard.withApplicableQuality (c : CharacteristicStandard) (test : Guard → Guard) : Guard :=
  match c with
  | .agreed term applicable conforms => .all [
      .check "Die vereinbarte Beschaffenheit ist für diesen Aspekt konkret bezeichnet" !term.isEmpty,
      fact agreedSource "Die Vereinbarung regelt die Beschaffenheit gerade dieser Reiseleistung rechtsverbindlich" applicable,
      test (fact agreedSource "Die verschaffte Leistung hat die vereinbarte Beschaffenheit" conforms)]
  | .contractualPurpose purpose noTerm governs suitable => .all [
      .check "Der vorausgesetzte Nutzen ist für diesen Aspekt konkret bezeichnet" !purpose.isEmpty,
      fact purposeSource "Die Beschaffenheit für diese Leistungsfrage ist nicht vereinbart" noTerm,
      fact purposeSource "Der bezeichnete Nutzen ist durch diesen Vertrag vorausgesetzt" governs,
      test (fact purposeSource "Die Leistung eignet sich für den vertraglich vorausgesetzten Nutzen" suitable)]
  | .ordinaryUse noTerm noPurpose suitable usual expected => .all [
      fact ordinarySource "Die Beschaffenheit ist für diesen Aspekt nicht vereinbart" noTerm,
      fact ordinarySource "Ein nach dem Vertrag vorausgesetzter Nutzen ist für diesen Aspekt nicht festgestellt und tatsächlich ausgeschlossen"
        noPurpose,
      test (.all [fact ordinarySource "Die Leistung eignet sich für den gewöhnlichen Nutzen" suitable,
        fact ordinarySource "Die Leistung hat die bei Pauschalreisen dieser Art übliche Beschaffenheit" usual,
        fact ordinarySource "Der Reisende kann die vorhandene Beschaffenheit bei dieser Art der Pauschalreise erwarten" expected])]
  | .unknown => gap agreedSource "Maßgeblicher Beschaffenheitsmaßstab dieser Reiseleistung ist geprüft"
  | .disputed => fact agreedSource "Maßgeblicher Beschaffenheitsmaßstab ist streitig" .disputed

def CharacteristicStandard.defect (c : CharacteristicStandard) : Guard := c.withApplicableQuality Guard.deny
def CharacteristicStandard.conforms (c : CharacteristicStandard) : Guard := c.withApplicableQuality id

inductive PerformanceHistory where
  | provided (event : Occurrence) (dueAt : Datum Tick) (delayLegallyUnreasonable : Evidence)
  | omitted (dueAt : Datum Tick) (absenceOfContractedPerformanceEstablishedAtReview : Evidence)
  /-- Ausstehende Reiseleistung mit künftiger Fälligkeit. -/
  | notYetDue (dueAt : Datum Tick)
  | unknown | disputed
  deriving Repr

def PerformanceHistory.defect (p : PerformanceHistory) (asOf : Tick) : Guard :=
  match p with
  | .provided event dueAt unreasonable =>
    if asOf < event.atTime then
      gap performanceSource "Die spätere Verschaffung klärt die frühere Leistungslage zum Bezugszeitpunkt nicht"
    else if event.established == .no then
      fact performanceSource "Ein als Verschaffung geführter Vorgang wurde ausdrücklich verneint" .disputed
    else
      .all [
        .check "Tatsächlich verschaffte Reiseleistung ist klar bezeichnet" !event.name.isEmpty,
        event.observed asOf "Die geprüfte Leistung ist verschafft" [performanceSource],
        dueAt.checked "Fälligkeit genau dieser Reiseleistung" [performanceSource] fun due =>
          .all [.check "Verschaffung erfolgte später als geschuldet" (due < event.atTime),
            fact performanceSource "Verspätung der konkreten Reiseleistung ist rechtlich unangemessen" unreasonable]]
  | .omitted dueAt absence =>
    dueAt.checked "Vertraglich oder rechtlich bestimmter Leistungszeitpunkt" [performanceSource] fun due =>
      if asOf < due then fact performanceSource "Geschuldeter Zeitpunkt der Reiseleistung ist bereits erreicht" .no
      else if absence == .no then
        fact performanceSource "Eine als Nichtleistung geführte Beobachtung wird ausdrücklich verneint" .disputed
      else fact performanceSource "Bis zur Bewertung wurde die nun geschuldete Leistung tatsächlich nicht verschafft" absence
  | .notYetDue dueAt =>
    dueAt.checked "Bestimmter künftiger Leistungszeitpunkt" [performanceSource] fun due =>
      if asOf < due then fact performanceSource "Leistung fehlt oder verspätet sich rechtlich bereits" .no
      else fact performanceSource "Die Einordnung als noch nicht fällig widerspricht der dokumentierten Zeit" .disputed
  | .unknown => gap performanceSource "Verschaffung und Leistungszeit der konkreten Reiseleistung"
  | .disputed => fact performanceSource "Verschaffung oder Leistungszeit der Reiseleistung ist streitig" .disputed

def PerformanceHistory.establishedProvision (p : PerformanceHistory) (asOf : Tick) : Guard :=
  match p with
  | .provided event _ _ => .all [
      .check "Verschaffte Reiseleistung ist im Leistungsbefund bezeichnet" !event.name.isEmpty,
      event.observed asOf "Leistung wurde tatsächlich bis zur Bewertung verschafft" [performanceSource]]
  | .omitted _ absence =>
    if absence == .no then fact performanceSource "Aussagen zur tatsächlichen Verschaffung und zur verzeichneten Nichtleistung widersprechen sich" .disputed
    else fact performanceSource "Die Leistung wurde bereits verschafft" (absentEvidence absence)
  | .notYetDue _ => fact performanceSource "Eine erfüllte Leistung ist für diesen Zeitpunkt belegt" .no
  | .unknown => gap performanceSource "Verschaffung ist bis zur Bewertung geprüft"
  | .disputed => fact performanceSource "Verschaffung ist streitig" .disputed

structure Assessment where
  scope : ServiceScope
  standard : CharacteristicStandard
  performance : PerformanceHistory
  deriving Repr

def Assessment.isDefective (a : Assessment) (b : Booking) (t : Trip) : Guard := .all [
  a.scope.bound b t supplySource,
  .any [.all [a.performance.establishedProvision t.asOf,a.standard.defect],a.performance.defect t.asOf]]

def Assessment.freeForExaminedAspect (a : Assessment) (b : Booking) (t : Trip) : Guard :=
  .all [a.scope.bound b t supplySource,a.standard.conforms,a.performance.establishedProvision t.asOf,
    .deny (a.performance.defect t.asOf)]

structure DefectFile where
  contract : String
  examined : List Assessment
  includesAllMaterialPerformanceQuestions : Evidence := .unknown
  deriving Repr

def DefectFile.coherent (f : DefectFile) : Guard :=
  if f.examined.isEmpty && f.includesAllMaterialPerformanceQuestions == .yes then
    fact supplySource "Die für vollständig erklärte Akte enthält für die Pauschalreise keinen einzigen Leistungsbefund" .disputed
  else if !(f.examined.map (fun a => (a.scope.service,a.scope.examinedIssue))).Nodup then
    fact supplySource "Derselbe Vertragsaspekt einer Reiseleistung trägt mehrere ungeklärte Prüfdatensätze" .disputed
  else .top

def DefectFile.coversKnownServices (f : DefectFile) (b : Booking) (t : Trip) : Guard := .all [
  fact supplySource "Vertragsakte umfasst sämtliche vereinbarten Leistungen dieser Pauschalreise"
    (contractServices b t).completeForTheLegalQuestion,
  .all ((contractServices b t).items.map fun service =>
    let membership := service.independent t
    if membership.established then
      if f.examined.any (fun a => a.scope.service == service.id && a.scope.contract == b.contractId &&
          !a.scope.examinedIssue.isEmpty) then
        .check s!"Für die bezeichnete Reiseleistung {service.id} ist ein konkreter Befund in der Prüfakte enthalten" true
      else if f.includesAllMaterialPerformanceQuestions == .yes then
        fact supplySource s!"Vollständig genannte Akte lässt die belegte Vertragsleistung {service.id} aus" .disputed
      else gap supplySource s!"Leistungsbefund zur bezeichneten Vertragsleistung {service.id}"
    else if membership.established false then .top
    else gap supplySource s!"Zuordnung der Vertragsleistung {service.id} zur konkret geprüften Pauschalreise")]

def DefectFile.containsDefect (f : DefectFile) (b : Booking) (t : Trip) : Guard :=
  let coverage := f.coversKnownServices b t
  let further := if coverage.established then absentEvidence f.includesAllMaterialPerformanceQuestions
    else if coverage.gaps.any (fun premise => premise.evidence == .disputed) then .disputed else .unknown
  .all [
    b.applies t,.check "Mängelakte gehört zur selben Pauschalreise" (f.contract == b.contractId),
    f.coherent,
    .any (f.examined.map (·.isDefective b t) ++ [
      fact supplySource "In einer weiteren für diese Prüfung einschlägigen Leistung besteht ein Reisemangel" further])]

def DefectFile.provesDefectFree (f : DefectFile) (b : Booking) (t : Trip) : Guard := .all [
  b.applies t,.check "Mängelakte gehört zur selben Pauschalreise" (f.contract == b.contractId),
  f.coherent,f.coversKnownServices b t,
  fact supplySource "Die Mängelakte erfasst alle erheblichen Reiseleistungen und die geprüften Leistungsaspekte"
    f.includesAllMaterialPerformanceQuestions,
  .all (f.examined.map (·.freeForExaminedAspect b t))]

inductive Remedy where
  | cure | selfRemedyAndExpense | replacements | accommodation | termination | reduction | damages | wastedExpenses
  deriving BEq, Repr

def Remedy.source : Remedy → String
  | .cure => "bgb.651i.3.1.1.request-remedy-under-section-651k-one"
  | .selfRemedyAndExpense => "bgb.651i.3.1.2.self-remedy-and-necessary-expenses-under-section-651k-two"
  | .replacements => "bgb.651i.3.1.3.replacement-travel-services-under-section-651k-three"
  | .accommodation => "bgb.651i.3.1.4.cost-of-necessary-lodging-under-section-651k-four-and-five"
  | .termination => "bgb.651i.3.1.5.termination-under-section-651l"
  | .reduction => "bgb.651i.3.1.6.reduction-rights-under-section-651m"
  | .damages => "bgb.651i.3.1.7.damages-under-section-651n"
  | .wastedExpenses => "bgb.651i.3.1.7.wasted-expenses-under-section-284"

def Remedy.referredFor (r : Remedy) (a : Assessment) (b : Booking) (t : Trip) : Guard := .all [
  a.isDefective b t,
  .fact "Ein konkreter Reisemangel ist für diese Folge eine gesetzliche Anknüpfungstatsache"
    .yes [remediesSource,r.source]]

end GermanLegalLean.BGB.PackageTravelDefects
