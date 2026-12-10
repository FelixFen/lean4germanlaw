import GermanLegalLean.Statutes.BGB.PartnershipLiquidationBasis
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipLiquidationBasisCases

open PartnershipFormationAndSeat (Company Registration)
open PartnershipFormationAndSeatCases (active subject formation time isOpen)
open PartnershipDissolutionGrounds (CompanyEvent GroundEvidence Opening AdditionalGround Deletion PartnerStructure Resolution)
open PartnershipLiquidationBasis

def point (id : String) (t : Tick) : CompanyEvent := ⟨subject,time id t,.unknown⟩
def decision : Resolution := ⟨point "Wirksamer Auflösungsbeschluss A20" 20,"A20",.yes⟩
def formedFor (d : GroundEvidence) (atTime : Tick := 40) : Phase := ⟨d,atTime,.yes,.yes,.yes⟩
def ordinaryAt (p : Phase) : WindingUp := ⟨p,.noApplicableProceeding p.key p.asOf .yes,.unknown,.found none,.yes⟩
def ordinary := ordinaryAt (formedFor (.resolution decision))
def opened : Opening := ⟨point "Wirksame Eröffnung der Insolvenz der Gesellschaft" 25,"Amtsgericht Köln","7 IN 111",subject,.yes⟩
def otherwiseOrdinaryButInsolvent := {ordinary with insolvency := .opened opened .yes .unknown}
def unrelatedOpening : Opening := {opened with debtor := {subject with agreement := "Vertrag der Nachbargesellschaft"}}
def directlyInsolvent := {ordinaryAt (formedFor (.opening opened) 25) with insolvency := .unknown}
def provedPartners : PartnerStructure := ⟨⟨subject,25,[⟨"Nord GmbH",.legalEntity,.yes,.yes⟩,⟨"Ufer GmbH",.legalEntity,.yes,.yes⟩],.yes⟩,[]⟩
def registeredBeforeDeletion : Registration := ⟨subject,.society,"Amtsgericht Köln","GsR 521",time "Wirksamer Eintrag GsR 521" 16,.yes,.found 25,.yes,.unknown,.unknown⟩
def erased : Deletion := ⟨point "Wirksame Löschung wegen Vermögenslosigkeit" 25,registeredBeforeDeletion,"Amtsgericht Köln","L-26",.yes,.yes,.unknown,
  .found ⟨subject,25,.yes,[⟨"Nord GmbH",.yes⟩,⟨"Ufer GmbH",.yes⟩]⟩⟩
def afterDeletion := ordinaryAt (formedFor (.deletion erased provedPartners))
def accountFound : DiscoveredAsset := ⟨afterDeletion.phase.key,"Nicht erfasstes Bankguthaben der gelöschten Gesellschaft",
  time "Verteilungsfähiges Bankguthaben wird gefunden" 32,.yes,.yes,.unknown⟩
def hasLaterAssets := {afterDeletion with property := .discovered accountFound}
def noLaterAssets := {afterDeletion with property := .confirmedNone afterDeletion.phase.key 40 .yes}
def laterAssetsOutsideScope := {afterDeletion with property := .discovered {accountFound with belongsToThisDissolvedCompany := .no}}
def earlierAsset := {accountFound with discovered := time "Nur vorheriges Vermögen genannt" 23}
def earlierAssets := {afterDeletion with property := .discovered earlierAsset .yes}

def dissolvesByCreditor : AdditionalGround := ⟨point "Privatgläubiger kündigt die Gesellschaft wirksam" 21,"Klausel über Auflösung durch Privatgläubiger",
  .memberPrivateCreditorTermination "Alma" "Egon" .yes,.yes,.yes⟩
def dissolvesByMemberInsolvency : AdditionalGround := ⟨point "Gesellschaft endet aufgrund eröffneter Insolvenz von Alma" 22,
  "Klausel über Auflösung bei Mitgliedsinsolvenz",.memberInsolvency "Alma" .yes,.yes,.yes⟩
def privateCreditorCase := ordinaryAt (formedFor (.additional dissolvesByCreditor))
def memberInsolvencyCase := ordinaryAt (formedFor (.additional dissolvesByMemberInsolvency))
def realPlan (p : Phase) : AlternativePlan := ⟨p.key,"A-91",time "Die Gesellschafter vereinbaren eine rechtlich wirksame andere Abwicklung" 29,
  .yes,.unknown,.unknown,.unknown⟩
def realConsent (p : Phase) (person : String) : SettlementConsent := ⟨p.key,"A-91",person,time "Wirksame Zustimmung zur Alternative A-91" 33,.yes⟩
def appointOrder (p : Phase) (kind : EstateControl) (name : String) (r : SettlementConsent) : EstateAuthority :=
  ⟨subject,"Alma","7 IN 123",kind,name,p.trigger active,time "Gerichtliche Bestellung oder Anordnung im Mitgliedsverfahren" 25,
    r.acted.name,r.acted.atTime,.yes,.yes,.unknown,.unknown⟩
def adminApproval : SpecialConsent :=
  let p := memberInsolvencyCase.phase
  let assent := realConsent p "Irina"
  .administrator "Irina" (appointOrder p .administrator "Irina" assent) assent

def debtorApproval : SpecialConsent :=
  let p := memberInsolvencyCase.phase
  let assent := realConsent p "Alma"
  .selfAdministeredDebtor (appointOrder p .selfAdministration "Alma" assent) assent

def withAlternative (w : WindingUp) (consent : SpecialConsent) : WindingUp :=
  {w with alternatives := .found (some {(realPlan w.phase) with neededConsent := consent})}

def defaultRule (topic : LiquidationTopic) : ChapterReview := .statutory ordinary.phase.key topic 40 .yes

def internalSurplusClause : LiquidationClause := ⟨ordinary.phase.key,.surplus,"§ 11 Abweichende Verteilung des Überschusses",
  formation.founded,.unknown,.yes⟩
def effectivePrivateClause : ChapterReview := .derogation internalSurplusClause .yes

def knownMember : MemberAt := ⟨subject,"Alma",40,.yes⟩
def administratorAct := time "Irina nimmt Almas Stellung im laufenden Liquidationsgeschäft wahr" 40

def actingForMember : AdministratorSubstitution :=
  let p := ordinary.phase
  let appointment : EstateAuthority := ⟨subject,"Alma","7 IN 246",.administrator,"Irina",time "Insolvenz erst nach der Auflösung" 31,
    time "Wirksame gerichtliche Verwalterbestellung" 33,administratorAct.name,40,.yes,.yes,.unknown,.unknown⟩
  ⟨p.key,knownMember,appointment,administratorAct,.yes⟩

def groupOfHeirs : JointHeirs := ⟨ordinary.phase.key,{knownMember with assessedAt := 31},time "Almas Erbfall nach der Auflösung" 31,["Mona","Merit"],.yes⟩
def commonAppointment : CommonAppointment := ⟨ordinary.phase.key,"Alma",["Mona","Merit"],"Karim",time "Wirksame gemeinsame Bestellung Karims" 33,.yes,.unknown⟩

def appointedOutsider : Selection := ⟨ordinary.phase.key,"A-73","Luise",time "Berufung der Nichtgesellschafterin Luise" 40,.agreement .unknown,.yes,.yes⟩
def ordinaryVote : VotingTerms := ⟨ordinary.phase.key,.appoint,40,"§ 9 Mehrheit bei gewöhnlichen Angelegenheiten",.yes,.unknown,.yes⟩
def specialVote : VotingTerms := {ordinaryVote with
  clause := "§ 9 erlaubt Entscheidungsmehrheit ausdrücklich auch für Liquidatoren"
  authorizesMajorityOnThisSpecificOfficeChange := .yes
  clauseOnlyConcernsOrdinaryDecisions := .no}
def knownExcludedVote := {ordinaryVote with authorizesMajorityOnThisSpecificOfficeChange := .no,clauseOnlyConcernsOrdinaryDecisions := .unknown}
def mostlyAgreed := {appointedOutsider with basis := .majorityResolution ordinaryVote .yes}

set_option maxRecDepth 27000
set_option maxHeartbeats 100000000

theorem company_insolvency_and_later_asset_discovery_are_distinct :
    (ordinary.ordinaryLiquidation active).established ∧
    (otherwiseOrdinaryButInsolvent.ordinaryLiquidation active).established false ∧
    (directlyInsolvent.ordinaryLiquidation active).established false ∧
    isOpen ({ordinary with insolvency := .opened unrelatedOpening .yes .unknown}.ordinaryLiquidation active) ∧
    (hasLaterAssets.ordinaryLiquidation active).established ∧
    (noLaterAssets.ordinaryLiquidation active).established false ∧
    (earlierAssets.ordinaryLiquidation active).established false ∧
    isOpen (laterAssetsOutsideScope.ordinaryLiquidation active) ∧
    isOpen (afterDeletion.ordinaryLiquidation active) := by decide +kernel

theorem alternative_settlements_depend_on_consent_of_the_right_person_in_its_protected_branch :
    ((withAlternative ordinary .unknown).otherForm active).established ∧
    ((withAlternative ordinary .unknown).ordinaryLiquidation active).established false ∧
    ((withAlternative privateCreditorCase (.creditor (realConsent privateCreditorCase.phase "Egon"))).otherForm active).established ∧
    isOpen ((withAlternative privateCreditorCase (.creditor (realConsent privateCreditorCase.phase "Fast gleicher Gläubiger"))).otherForm active) ∧
    ((withAlternative memberInsolvencyCase adminApproval).otherForm active).established ∧
    ((withAlternative memberInsolvencyCase debtorApproval).otherForm active).established ∧
    isOpen ((withAlternative memberInsolvencyCase (.creditor (realConsent memberInsolvencyCase.phase "Alma"))).otherForm active) := by decide +kernel

theorem provisions_and_contractual_derogations_are_applied_to_their_actual_legal_topics :
    ((defaultRule .surplus).statutoryFor active ordinary .surplus).established ∧
    (effectivePrivateClause.contractGoverns active ordinary .surplus).established ∧
    (effectivePrivateClause.statutoryFor active ordinary .surplus).established false ∧
    isOpen (effectivePrivateClause.statutoryFor active ordinary .creditorSatisfaction) ∧
    ({internalSurplusClause with topic := .courtAppointment}.applies active ordinary.phase .courtAppointment).established false := by decide +kernel

theorem appointment_in_default_substitution_and_common_representation_are_separate :
    (knownMember.calledByDefault active ordinary (defaultRule .appointingMembers)).established ∧
    ({knownMember with legalMembershipAtMarker := .no}.calledByDefault active ordinary (defaultRule .appointingMembers)).established false ∧
    (actingForMember.actsInMembersPlace active ordinary).established ∧
    ({actingForMember with appointment := {actingForMember.appointment with control := .selfAdministration}}.actsInMembersPlace active ordinary).established false ∧
    (groupOfHeirs.mustAppoint active ordinary).established ∧
    ({groupOfHeirs with heirs := ["Nur ein Erbe"]}.mustAppoint active ordinary).established false ∧
    (commonAppointment.effects groupOfHeirs active ordinary).established ∧
    ({commonAppointment with personsActingTogether := ["Mona","Andere Person"]}.effects groupOfHeirs active ordinary).established false := by decide +kernel

theorem appointment_is_distinct_from_majority_rule_and_preserves_an_independent_court_route :
    (appointedOutsider.appoints ordinary active).established ∧
    (appointedOutsider.leavesCourtRouteAvailable ordinary active).established ∧
    (ordinaryVote.doesNotCoverInDoubt ordinary active .appoint).established ∧
    (knownExcludedVote.doesNotCoverInDoubt ordinary active .appoint).established ∧
    ({ordinaryVote with action := .remove}.doesNotCoverInDoubt ordinary active .remove).established ∧
    (mostlyAgreed.appoints ordinary active).established false ∧
    ({mostlyAgreed with basis := .majorityResolution specialVote .yes}.appoints ordinary active).established ∧
    (specialVote.doesNotCoverInDoubt ordinary active .appoint).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "735-LIQUIDATION-VERMÖGEN-UND-INSOLVENZ" "Nach wirksamer Auflösung werden gewöhnliche Liquidation, Insolvenz über das Gesellschaftsvermögen und nach einer tatsächlichen Löschung neu gefundenes verteilbares Vermögen einzeln geprüft." 40 [
    result "regelweg" "Die rechtswirksam aufgelöste Gesellschaft ist im gesetzlichen Regelweg zu liquidieren" [liquidationSource]
      (ordinary.ordinaryLiquidation active),
    result "eröffnete-insolvenz" "Die tatsächlich eröffnete Insolvenz über das eigene Gesellschaftsvermögen verdrängt die gesellschaftsrechtliche Liquidation"
      [companyInsolvencySource] (.deny (otherwiseOrdinaryButInsolvent.insolvency.doesNotDisplaceLiquidation otherwiseOrdinaryButInsolvent.phase active)),
    result "fremde-insolvenzakte" "Das allein vorgelegte Verfahren einer anderen Gesellschaft belegt die Anwendbarkeit der gewöhnlichen Liquidation"
      [companyInsolvencySource] ({ordinary with insolvency := .opened unrelatedOpening .yes .unknown}.ordinaryLiquidation active),
    result "nachträgliches-vermögen" "Das nach der Vermögenslosigkeitslöschung tatsächlich gefundene verteilbare Guthaben eröffnet die Liquidation"
      [discoveredAssetsSource] (hasLaterAssets.ordinaryLiquidation active),
    result "kein-vermögen" "Die vollständige Akte ohne verteilbares Vermögen nach der Löschung trägt die gewöhnliche Liquidation"
      [discoveredAssetsSource] (noLaterAssets.ordinaryLiquidation active)],
  demo "735-ANDERE-ABWICKLUNG-UND-ZUSTIMMUNG" "Die Gesellschafter vereinbaren die Übernahme des abwickelnden Betriebs. Der vertragliche Auflösungsgrund entscheidet, ob eine zusätzliche Zustimmung des Gläubigers, des Insolvenzverwalters oder des Schuldners in Eigenverwaltung geprüft werden muss." 40 [
    result "alternative-abwicklung" "Die gewöhnliche andere Abwicklung ist wirksam vereinbart und verdrängt die gewöhnliche Liquidation" [alternativeSource]
      ((withAlternative ordinary .unknown).otherForm active),
    result "kündigender-gläubiger" "Die andere Abwicklung wird durch die wirksame Zustimmung des tatsächlich kündigenden Privatgläubigers gestützt"
      [creditorConsentSource] ((withAlternative privateCreditorCase (.creditor (realConsent privateCreditorCase.phase "Egon"))).otherForm active),
    result "fremder-gläubiger" "Die Zustimmung eines anderen Gläubigers trägt die abweichende Abwicklung"
      [creditorConsentSource] ((withAlternative privateCreditorCase (.creditor (realConsent privateCreditorCase.phase "Gerd"))).otherForm active),
    result "verwalter" "Die wirksame Zustimmung der bestellten Insolvenzverwalterin im konkret bezeichneten Verfahren trägt die andere Abwicklung"
      [administratorConsentSource] ((withAlternative memberInsolvencyCase adminApproval).otherForm active),
    result "eigenverwaltung" "Die Zustimmung der Schuldnerin bei konkret geprüfter Eigenverwaltung trägt die andere Abwicklung"
      [debtorConsentSource] ((withAlternative memberInsolvencyCase debtorApproval).otherForm active),
    result "sachlich-gebundene-klausel" "Die zulässige gesellschaftsvertragliche Regel geht beim konkret geprüften Überschuss der gesetzlichen Regel vor"
      [chapterSource] (effectivePrivateClause.contractGoverns active ordinary .surplus)],
  demo "736-AMT-VERWALTER-UND-MITERBEN" "Alma ist im gesetzlichen Regelweg berufen. Bei wirksamer Verwalterbestellung nach Auflösung übt Irina diese Stellung aus. Im Fall von Almas Tod sind mehrere Erben derselben Position festgestellt." 40 [
    result "berufen" "Die Berufung der bezeichneten Gesellschafterin folgt aus der gesetzlichen Ausgangsregel"
      [allPartnersSource] (knownMember.calledByDefault active ordinary (defaultRule .appointingMembers)),
    result "verwalter-in-der-stellung" "Die bestellte Insolvenzverwalterin nimmt bei diesem Geschäft die Liquidationsposition der Mitgliedsschuldnerin wahr"
      [administratorSource] (actingForMember.actsInMembersPlace active ordinary),
    result "gemeinsam-vertreten" "Mehrere Erben, die der konkreten Liquidationsposition nachfolgen, müssen einen gemeinsamen Vertreter bestellen"
      [jointHeirsSource] (groupOfHeirs.mustAppoint active ordinary),
    result "einzelerbe" "Die Pflicht zur gemeinsamen Bestellung trifft dieselbe Erbfolge auch bei nur einem vorhandenen Erben"
      [jointHeirsSource] ({groupOfHeirs with heirs := ["Nur ein Erbe"]}.mustAppoint active ordinary)],
  demo "736-EINZELBERUFUNG-BESCHLUSS-UND-GERICHT" "Luise gehört nicht der Gesellschaft an. Der Vertrag beruft sie im Grundfall zur Liquidatorin. Eine Variante will dieselbe Berufung nur auf eine allgemeine Mehrheitsklausel stützen." 40 [
    result "einzelne-berufung" "Der konkret wirksame Gesellschaftsvertrag kann eine außenstehende Liquidatorin berufen"
      [appointedSource] (appointedOutsider.appoints ordinary active),
    result "gerichtlicher-weg" "Die wirksame vertragliche Berufung belässt den besonderen gerichtlichen Weg unter seinen eigenen Voraussetzungen"
      [courtPreservedSource] (appointedOutsider.leavesCourtRouteAvailable ordinary active),
    result "zweifel-mehrheit" "Die für gewöhnliche Beschlüsse festgestellte Mehrheitsklausel umfasst die besondere Berufung im Zweifel nicht"
      [majoritySource] (ordinaryVote.doesNotCoverInDoubt ordinary active .appoint),
    result "konkrete-mehrheitsentscheidung" "Eine allein von der allgemeinen Mehrheitsklausel getragene Berufungsentscheidung gilt hier als wirksam"
      [majoritySource] (mostlyAgreed.appoints ordinary active)]]

def package : Package := ⟨"partnership-liquidation-basis","Liquidationsbeginn, andere Abwicklung und Liquidatoren nach §§ 735–736 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipLiquidationBasisCases
