import GermanLegalLean.Statutes.BGB.ConsumerBuildingDescription
import GermanLegalLean.Statutes.BGB.ConsumerConstructionDocuments
import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal
import GermanLegalLean.Statutes.BGB.WorkAcceptance

namespace GermanLegalLean.BGB.ConsumerConstructionMandatory

open ConsumerContractScope (Contract)
open ConsumerBuildingDescription (ConsumerDeclaration EssentialPlanning)
open ConsumerConstructionWithdrawal (NotarialFile)
open PerformanceBreach (Occurrence)
open WorkContracts (Review fact gap)

abbrev ConstructionContext := ConsumerConstructionContracts.Context
abbrev deviationSource := "bgb.650o.1.prohibition-of-deviations-to-the-consumers-detriment"
abbrev circumventionSource := "bgb.650o.2.protection-despite-circumvention-by-other-arrangements"

inductive Provision where
  | acceptanceWarning
  | consumerConstruction
  | constructionTextForm
  | constructionChapter
  | descriptionDisclosure
  | descriptionIncorporation
  | descriptionInterpretation
  | bindingCompletionTerms
  | withdrawalRight
  | withdrawalInstruction
  | advanceDocumentation
  | finalDocumentation
  | thirdPartyDocumentation
  | unlisted (location : String)
  | unknown | disputed
  deriving Repr

def Provision.label : Provision → String
  | .acceptanceWarning => "§ 640 Abs. 2 Satz 2"
  | .consumerConstruction => "§ 650i Abs. 1"
  | .constructionTextForm => "§ 650i Abs. 2"
  | .constructionChapter => "§ 650i Abs. 3"
  | .descriptionDisclosure => "§ 650j"
  | .descriptionIncorporation => "§ 650k Abs. 1"
  | .descriptionInterpretation => "§ 650k Abs. 2"
  | .bindingCompletionTerms => "§ 650k Abs. 3"
  | .withdrawalRight => "§ 650l Satz 1"
  | .withdrawalInstruction => "§ 650l Satz 2"
  | .advanceDocumentation => "§ 650n Abs. 1"
  | .finalDocumentation => "§ 650n Abs. 2"
  | .thirdPartyDocumentation => "§ 650n Abs. 3"
  | .unlisted location => location
  | .unknown => "offene Fundstelle"
  | .disputed => "streitige Fundstelle"

def Provision.references : Provision → List String
  | .acceptanceWarning => [WorkAcceptance.consumerWarningSource,WorkAcceptance.warningFormSource]
  | .consumerConstruction => [ConsumerConstructionContracts.scopeSource]
  | .constructionTextForm => [ConsumerConstructionContracts.formSource]
  | .constructionChapter => [ConsumerConstructionContracts.chapterSource]
  | .descriptionDisclosure => [ConsumerBuildingDescription.disclosureSource,ConsumerBuildingDescription.planningExceptionSource]
  | .descriptionIncorporation => [ConsumerBuildingDescription.incorporationSource,ConsumerBuildingDescription.expressDepartureSource]
  | .descriptionInterpretation => [ConsumerBuildingDescription.interpretSource,ConsumerBuildingDescription.doubtSource]
  | .bindingCompletionTerms => [ConsumerBuildingDescription.completionSource,ConsumerBuildingDescription.durationSource,
      ConsumerBuildingDescription.defaultSource]
  | .withdrawalRight => [ConsumerConstructionWithdrawal.rightSource,ConsumerConstructionWithdrawal.notarialSource]
  | .withdrawalInstruction => [ConsumerConstructionWithdrawal.noticeSource]
  | .advanceDocumentation => [ConsumerConstructionDocuments.plannedSource,ConsumerConstructionDocuments.exemptionSource]
  | .finalDocumentation => [ConsumerConstructionDocuments.completionSource]
  | .thirdPartyDocumentation => [ConsumerConstructionDocuments.thirdSource]
  | _ => []

inductive Setting where
  | consumerWork (work : Review) (roles : Contract)
  | construction (context : ConstructionContext)
  deriving Repr

def Setting.contract : Setting → Contract
  | .consumerWork _ roles => roles
  | .construction c => c.contract

def Setting.asOf : Setting → Option Tick
  | .consumerWork w _ => w.asOf.tick?
  | .construction c => some c.asOf

def Setting.consumerWorkInScope (s : Setting) (source : String) : Guard :=
  match s with
  | .construction c => c.chapterApplies
  | .consumerWork w c =>
    match s.asOf,w.concluded.when?.bind AvoidanceGrounds.Moment.tick? with
    | some atReview,some conclusion =>
      let consumerReview : ConsumerContractScope.Facts := {contract := c,asOf := atReview}
      .all [w.scope source,consumerReview.base,consumerReview.consumer,consumerReview.closed,
        .check "Verbrauchereigenschaft ist demselben Werkvertrag und seinen Parteien zum Vertragsschluss zugeordnet"
          (w.ref.id == c.id && w.ref.customer == c.customer && w.ref.contractor == c.business && conclusion == c.atTime)]
    | _,_ => gap source "Werkvertrag, Vertragsschluss und Verbrauchereigenschaft sind zeitlich zugeordnet"

def Provision.applicability (p : Provision) (s : Setting) (source : String) : Guard :=
  match p with
  | .unlisted location => .check s!"{location} gehört zu den in § 650o genannten Vorschriften" false
  | .unknown => gap source "Von der Abweichung oder Gestaltung betroffene Vorschrift"
  | .disputed => fact source "Betroffene Vorschrift ist streitig" .disputed
  | .acceptanceWarning => s.consumerWorkInScope WorkAcceptance.consumerWarningSource
  | _ =>
    match s with
    | .consumerWork _ _ => gap source "Für diese Vorschrift sind die Voraussetzungen des Verbraucherbauvertrags festgestellt"
    | .construction c => .all [
      (match p with
       | .withdrawalInstruction | .descriptionDisclosure => c.proposalForBuilding
       | _ => c.chapterApplies),
      (match p with
       | .descriptionIncorporation | .withdrawalRight | .withdrawalInstruction =>
         .deny (c.landComponent.forDevelopment source)
       | _ => .top),
      .check s!"{p.label} ist ausdrücklich in § 650o in Bezug genommen" (!p.references.isEmpty)]

inductive PositionReview where
  | separatelyAssessed (requirementsAndLocalExceptionsSupportThisProtection : Evidence)
  | dutyToDescribe (planning : EssentialPlanning)
  | withdrawalAtConclusion (notarial : NotarialFile)
  | adviceBeforeDeclaration (declaration : ConsumerDeclaration) (notarialCourse : NotarialFile)
  | dutyToSupply (documents : ConsumerConstructionDocuments.Duty)
  | unknown | disputed
  deriving Repr

def PositionReview.qualifies (r : PositionReview) (p : Provision) (s : Setting) (source : String) : Guard :=
  let missing := gap source s!"Anwendbarkeit der konkret betroffenen Schutzwirkung aus {p.label} auf diesen Sachverhalt"
  match p,s,r with
  | _,_,.disputed => fact source "Anwendbarkeit der konkret betroffenen Schutzwirkung ist streitig" .disputed
  | .descriptionDisclosure,.construction c,.dutyToDescribe planning =>
    ConsumerBuildingDescription.mustDisclose c planning
  | .withdrawalRight,.construction c,.withdrawalAtConclusion notarial =>
    ConsumerConstructionWithdrawal.rightAttaches c notarial
  | .withdrawalInstruction,.construction c,.adviceBeforeDeclaration declaration course =>
    ConsumerConstructionWithdrawal.noticeOwed c declaration course
  | .advanceDocumentation,.construction c,.dutyToSupply d =>
    .all [.check "Die geprüfte Pflicht betrifft Planungsunterlagen vor Ausführung" (d.phase == .preparation),d.owed c]
  | .finalDocumentation,.construction c,.dutyToSupply d =>
    .all [.check "Die geprüfte Pflicht betrifft Unterlagen bei Fertigstellung" (d.phase == .completion),d.owed c]
  | .thirdPartyDocumentation,.construction c,.dutyToSupply d =>
    .all [.check "Die geprüfte Pflicht beruht auf einem Nachweisverlangen eines Dritten"
      (match d.reason with | .thirdParty _ => true | _ => false),d.owed c]
  | .descriptionDisclosure,_,_ | .withdrawalRight,_,_ | .withdrawalInstruction,_,_
  | .advanceDocumentation,_,_ | .finalDocumentation,_,_ | .thirdPartyDocumentation,_,_ => missing
  | _,_,.separatelyAssessed evidence =>
    fact source "Eigenständige Prüfung trägt gerade die betroffene Schutzposition einschließlich ihrer tatbestandlichen Grenzen"
      evidence
  | _,_,_ => missing

def Setting.event (s : Setting) (e : Occurrence) (source label : String) : Guard :=
  match s.asOf with
  | some atReview => .all [
    fact source "Vereinbarung oder andere Gestaltung ist eindeutig bezeichnet" (if e.name.isEmpty then .unknown else .yes),
    e.observed atReview label [source]]
  | none => gap source "Bewertungszeitpunkt der für diese Gestaltung maßgeblichen Tatsachen"

structure Clause where
  contract : String
  consumer : String
  provision : Provision
  agreed : Occurrence
  statutoryPosition : String
  contractPosition : String
  changesProtectedStatutoryEffect : Evidence := .unknown
  worsensPositionOfThisConsumer : Evidence := .unknown
  position : PositionReview := .unknown
  deriving Repr

def Clause.barred (a : Clause) (s : Setting) : Guard := .all [
  a.provision.applicability s deviationSource,
  a.position.qualifies a.provision s deviationSource,
  .check "Abweichung betrifft genau den Vertrag und Verbraucher dieses Schutzverhältnisses"
    (a.contract == s.contract.id && a.consumer == s.contract.customer),
  s.event a.agreed deviationSource "Abweichende Vereinbarung",
  fact deviationSource "Gesetzliche und abweichend vereinbarte Position sind konkret bezeichnet"
    (if a.statutoryPosition.isEmpty || a.contractPosition.isEmpty then .unknown else .yes),
  fact deviationSource "Die Klausel verändert die Rechtswirkung der bezeichneten Vorschrift"
    a.changesProtectedStatutoryEffect,
  fact deviationSource "Die konkrete Änderung verschlechtert die Rechtsposition dieses Verbrauchers"
    a.worsensPositionOfThisConsumer]

inductive StructureKind where
  | formalSeparation | alternativeLegalStructure
  | noSeparateStructure | unknown | disputed
  deriving Repr

def StructureKind.qualifies (k : StructureKind) (instruments : List String) : Guard :=
  match k with
  | .formalSeparation => .check "Mehrere verschiedene Gestaltungsmittel für die Aufteilung sind bezeichnet"
      (instruments.length ≥ 2 && instruments.Nodup && instruments.all (!·.isEmpty))
  | .alternativeLegalStructure => .check "Mindestens ein konkretes anderweitiges Gestaltungsmittel ist bezeichnet"
      (!instruments.isEmpty && instruments.Nodup && instruments.all (!·.isEmpty))
  | .noSeparateStructure => fact circumventionSource "Eine anderweitige Gestaltung liegt vor" .no
  | .unknown => gap circumventionSource "Art der anderweitigen Gestaltung"
  | .disputed => fact circumventionSource "Art der anderweitigen Gestaltung ist streitig" .disputed

structure Arrangement where
  materialContract : String
  consumer : String
  provision : Provision
  used : Occurrence
  kind : StructureKind
  instruments : List String
  plansTogetherConstituteThisProtectedTransaction : Evidence := .unknown
  stripsProtectedEffectInOperation : Evidence := .unknown
  position : PositionReview := .unknown
  deriving Repr

def Arrangement.protectionContinues (a : Arrangement) (s : Setting) : Guard := .all [
  a.provision.applicability s circumventionSource,
  a.position.qualifies a.provision s circumventionSource,
  .check "Die geprüfte materielle Transaktion und der betroffene Verbraucher sind zugeordnet"
    (a.materialContract == s.contract.id && a.consumer == s.contract.customer),
  s.event a.used circumventionSource "Verwendung der anderweitigen Gestaltung",
  a.kind.qualifies a.instruments,
  fact circumventionSource "Die bezeichneten Gestaltungsmittel bilden bei der gebotenen Sachprüfung dieses Schutzverhältnis"
    a.plansTogetherConstituteThisProtectedTransaction,
  fact circumventionSource "Die Gestaltung unterläuft die konkret bezeichnete gesetzliche Schutzwirkung im Ergebnis"
    a.stripsProtectedEffectInOperation]

end GermanLegalLean.BGB.ConsumerConstructionMandatory
