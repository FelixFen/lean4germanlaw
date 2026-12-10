import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds

namespace GermanLegalLean.BGB.PartnershipLiquidationBasis

open PartnershipFormationAndSeat (Company Ref Members distinctPeople followsOrSameEvent)
open PartnershipDissolutionGrounds (Ground GroundKey GroundEvidence Opening)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev liquidationSource := "bgb.735.1.1.liquidation-follows-dissolution"
abbrev companyInsolvencySource := "bgb.735.1.1.open-company-insolvency-displaces-liquidation"
abbrev discoveredAssetsSource := "bgb.735.1.2.liquidation-after-assetless-deletion-only-for-later-discovered-distributable-assets"
abbrev alternativeSource := "bgb.735.2.1.partners-may-agree-another-form-of-winding-up"
abbrev creditorConsentSource := "bgb.735.2.2.consent-of-the-terminating-private-creditor"
abbrev administratorConsentSource := "bgb.735.2.2.consent-of-the-insolvent-members-administrator"
abbrev debtorConsentSource := "bgb.735.2.3.consent-of-the-debtor-under-self-administration"
abbrev chapterSource := "bgb.735.3.1.liquidation-chapter-governs-unless-contract-lawfully-varies-it"
abbrev allPartnersSource := "bgb.736.1.1.all-members-serve-as-liquidators-by-default"
abbrev administratorSource := "bgb.736.2.1.appointed-member-insolvency-administrator-acts-in-the-members-place"
abbrev jointHeirsSource := "bgb.736.3.1.coheirs-appoint-one-common-representative"
abbrev appointedSource := "bgb.736.4.1.contract-or-resolution-can-appoint-selected-members-or-outsiders"
abbrev courtPreservedSource := "bgb.736.4.2.designated-court-appointment-remains-available"
abbrev majoritySource := "bgb.736.5.1.general-majority-clause-does-not-in-doubt-cover-office-appointment-or-removal"

structure Phase where
  dissolution : GroundEvidence
  asOf : Tick
  currentRegimeGovernsDissolution : Evidence := .unknown
  effectiveAtSharedMarker : Evidence := .unknown
  dissolutionStillGovernsThisStage : Evidence := .unknown
  deriving Repr

def Phase.key (p : Phase) : GroundKey := p.dissolution.key

def Phase.trigger (p : Phase) (c : Company) : Occurrence :=
  let proof := p.dissolution.evaluate c
  ⟨proof.id.event,proof.id.time,if proof.conditions.established then .yes
    else if proof.conditions.established false then .no else .unknown⟩

def Phase.applies (p : Phase) (c : Company) (source : String) : Guard := .all [
  (p.dissolution.evaluate c).conditions,
  .check "Wirksame Auflösung liegt bis zum Prüfzeitpunkt dieser Gesellschaft vor"
    (p.key.company == c.formation.ref && p.key.time ≤ p.asOf && p.asOf ≤ c.formation.asOf),
  (if p.key.time == p.asOf then fact source "Auflösung ist im geprüften Moment bei gleicher Marke bereits wirksam"
    p.effectiveAtSharedMarker else .top),
  fact source "Die für die Prüfung maßgebliche Auflösung unterliegt der gepinnten geltenden Rechtslage"
    p.currentRegimeGovernsDissolution,
  fact source "Die abgegrenzte Phase unterliegt weiterhin genau dieser Auflösung"
    p.dissolutionStillGovernsThisStage]

inductive CompanyInsolvency where
  | noApplicableProceeding (ground : GroundKey) (atTime : Tick) (checked : Evidence)
  | opened (order : Opening) (appliesAtEvaluation : Evidence) (beforeReviewAtSharedMarker : Evidence)
  | unknown | disputed
  deriving Repr

def CompanyInsolvency.doesNotDisplaceLiquidation (i : CompanyInsolvency) (p : Phase) (c : Company) : Guard :=
  if p.key.ground == .insolvencyOpening && p.key.time == p.asOf && p.effectiveAtSharedMarker == .yes &&
      (p.dissolution.evaluate c).conditions.established then
    match i with
    | .noApplicableProceeding key atTime .yes =>
      if key == p.key && atTime == p.asOf then
        fact companyInsolvencySource "Dasselbe Verfahren ist bei seiner festgestellten Eröffnung zugleich ausdrücklich ausgeschlossen" .disputed
      else .deny (fact companyInsolvencySource "Die konkrete Eröffnung des Gesellschaftsinsolvenzverfahrens ist zugleich der wirksame Auflösungsgrund" .yes)
    | _ => .deny (fact companyInsolvencySource "Die konkrete Eröffnung des Gesellschaftsinsolvenzverfahrens ist zugleich der wirksame Auflösungsgrund" .yes)
  else match i with
  | .noApplicableProceeding key atTime checked =>
    if key != p.key || atTime != p.asOf then gap companyInsolvencySource "Akte klärt das Verfahren über das Vermögen genau dieser Gesellschaft und dieser Phase nicht"
    else if checked == .no then gap companyInsolvencySource "Die Abwesenheit eines verdrängenden Verfahrens ist noch nicht geprüft"
    else fact companyInsolvencySource "Für das Gesellschaftsvermögen ist im maßgeblichen Zeitpunkt kein verdrängendes eröffnetes Insolvenzverfahren festgestellt" checked
  | .opened relevant inForce shared =>
    if relevant.debtor != c.formation.ref || relevant.opened.company != c.formation.ref then
      gap companyInsolvencySource "Ein Verfahren über anderes Vermögen klärt die Gesellschaftsinsolvenz dieser Gesellschaft nicht"
    else
      let now := Guard.all [relevant.effective c,
        relevant.opened.occurrence.observed p.asOf "Die konkrete Eröffnung des Gesellschaftsinsolvenzverfahrens war bereits erfolgt" [companyInsolvencySource],
        chronology companyInsolvencySource [p.trigger c,relevant.opened.occurrence],
        (if relevant.opened.occurrence.atTime == p.asOf then fact companyInsolvencySource
          "Das Verfahren war bei gemeinsamer Marke im geprüften Moment bereits eröffnet" shared else .top),
        fact companyInsolvencySource "Das tatsächlich eröffnete Verfahren verdrängt im konkret beurteilten Zeitpunkt die gesellschaftsrechtliche Liquidation" inForce]
      if now.established then .deny now
      else if now.established false then gap companyInsolvencySource "Die angeführte Eröffnung klärt das Fehlen eines anderen verdrängenden Verfahrens nicht"
      else now
  | .unknown => gap companyInsolvencySource "Eröffnetes Insolvenzverfahren über das Vermögen genau dieser Gesellschaft"
  | .disputed => fact companyInsolvencySource "Ein verdrängendes Gesellschaftsinsolvenzverfahren ist streitig" .disputed

structure DiscoveredAsset where
  dissolution : GroundKey
  asset : String
  discovered : Occurrence
  belongsToThisDissolvedCompany : Evidence := .unknown
  distributablePropertyStillExists : Evidence := .unknown
  followedDeletionAtSharedMarker : Evidence := .unknown
  deriving Repr

inductive AssetInvestigation where
  | discovered (asset : DiscoveredAsset) (otherAssetsRuledOut : Evidence := .unknown)
  | confirmedNone (dissolution : GroundKey) (atTime : Tick) (fullyInvestigated : Evidence)
  | unknown | disputed
  deriving Repr

def AssetInvestigation.meetsDeletionCondition (history : AssetInvestigation) (p : Phase) (c : Company) : Guard :=
  if p.key.ground != .registryDeletionWithoutAssets then .top
  else match history with
  | .discovered asset complete =>
    if asset.dissolution != p.key then gap discoveredAssetsSource "Fundakte gehört zu einem anderen Löschungsvorgang"
    else
      let dates := chronology discoveredAssetsSource [p.trigger c,asset.discovered]
      if !dates.established then dates
      else
        let found := Guard.all [
          .check "Nachträglich gefundenes Vermögensstück ist konkret bezeichnet" (!asset.asset.isEmpty && !asset.discovered.name.isEmpty),
          asset.discovered.observed p.asOf "Konkreter Vermögensfund ist tatsächlich erfolgt" [discoveredAssetsSource],
          ordered discoveredAssetsSource "Der Fund liegt nach der konkret geprüften Löschung" (p.trigger c) asset.discovered
            asset.followedDeletionAtSharedMarker,
          fact discoveredAssetsSource "Dieses Vermögensstück gehört gerade der wegen Vermögenslosigkeit gelöschten Gesellschaft" asset.belongsToThisDissolvedCompany,
          fact discoveredAssetsSource "Das konkret aufgefundene Vermögen ist aktuell noch vorhanden und unterliegt der Verteilung" asset.distributablePropertyStillExists]
        if found.established false && complete != .yes then
          gap discoveredAssetsSource "Der unzureichende Einzelbeleg klärt weiteres nach Löschung vorhandenes verteilungsfähiges Vermögen nicht"
        else found
  | .confirmedNone key atTime full =>
    if key != p.key || atTime != p.asOf then gap discoveredAssetsSource "Abschließender Vermögensbefund nach genau dieser Löschung"
    else if full == .no then gap discoveredAssetsSource "Unvollständige Prüfung klärt die Existenz nachträglich verteilbaren Vermögens nicht"
    else .deny (fact discoveredAssetsSource "Vollständige Prüfung ergibt kein nach Löschung vorhandenes verteilungsfähiges Vermögen" full)
  | .unknown => gap discoveredAssetsSource "Nach dieser Löschung tatsächlich vorhandenes, der Verteilung unterliegendes Gesellschaftsvermögen"
  | .disputed => fact discoveredAssetsSource "Nach der bezeichneten Löschung verteilbares Vermögen ist streitig" .disputed

structure SettlementConsent where
  dissolution : GroundKey
  agreement : String
  declaredBy : String
  acted : Occurrence
  legallyConsentedToThisSettlement : Evidence := .unknown
  deriving Repr

def SettlementConsent.matches (s : SettlementConsent) (p : Phase) (c : Company) (name byWhom source : String)
    (legalBasis : Occurrence) : Guard :=
  if s.dissolution != p.key || s.agreement != name || s.declaredBy != byWhom then
    gap source "Zustimmungsakte gehört nicht zu dieser Abwicklung und der dafür zuständigen Person"
  else .all [
    .check "Konkrete Zustimmung ist als individueller Vorgang bezeichnet" !s.acted.name.isEmpty,
    s.acted.observed p.asOf "Die Zustimmung liegt in der geprüften Phase zeitlich vor" [source],
    chronology source [c.formation.founded,p.trigger c,legalBasis,s.acted],
    fact source "Diese Person hat der konkret bezeichneten anderen Abwicklung rechtlich wirksam zugestimmt" s.legallyConsentedToThisSettlement]

inductive EstateControl where | administrator | selfAdministration
  deriving BEq, Repr

structure EstateAuthority where
  company : Ref
  member : String
  proceeding : String
  control : EstateControl
  authorityHolder : String
  opened : Occurrence
  empowered : Occurrence
  relevantAction : String
  assessedAt : Tick
  decidedForThisMembersEstate : Evidence := .unknown
  currentlyEmpoweredForThisAct : Evidence := .unknown
  openedBeforeEmpowermentAtSharedMarker : Evidence := .unknown
  empoweredBeforeActionAtSharedMarker : Evidence := .unknown
  deriving Repr

def EstateAuthority.operatesAt (a : EstateAuthority) (c : Company) (actorAct : Occurrence) (source : String) : Guard := .all [
  .check "Gerichtliche Befugnis betrifft exakt das Vermögen des bezeichneten Gesellschafters"
    (a.company == c.formation.ref && !a.member.isEmpty && !a.proceeding.isEmpty && !a.authorityHolder.isEmpty &&
      !a.opened.name.isEmpty && !a.empowered.name.isEmpty && a.relevantAction == actorAct.name && a.assessedAt == actorAct.atTime),
  a.opened.observed actorAct.atTime "Das Insolvenzverfahren über das Vermögen dieses Gesellschafters ist bereits tatsächlich eröffnet" [source],
  a.empowered.observed actorAct.atTime "Die konkret zugeordnete Bestellung oder Anordnung ist bereits feststellbar" [source],
  chronology source [c.formation.founded,a.opened,a.empowered,actorAct],
  followsOrSameEvent source "Eröffnung und Bestellung oder Anordnung sind zeitlich einander zugeordnet"
    a.opened a.empowered a.openedBeforeEmpowermentAtSharedMarker,
  followsOrSameEvent source "Die gerichtlich begründete Rolle wirkt bei der konkret geprüften Handlung bereits"
    a.empowered actorAct a.empoweredBeforeActionAtSharedMarker,
  fact source "Die gerichtlich begründete Rolle ist für genau dieses Verfahren über dieses Gesellschaftervermögen zugeordnet"
    a.decidedForThisMembersEstate,
  fact source "Die Befugnis der bezeichneten Person bestand für genau den betrachteten Vorgang"
    a.currentlyEmpoweredForThisAct]

inductive SpecialConsent where
  | creditor (consent : SettlementConsent)
  | administrator (person : String) (role : EstateAuthority) (consent : SettlementConsent)
  | selfAdministeredDebtor (role : EstateAuthority) (consent : SettlementConsent)
  | unknown | disputed
  deriving Repr

structure AlternativePlan where
  dissolution : GroundKey
  id : String
  agreed : Occurrence
  legallyOperativeAlternative : Evidence := .unknown
  incorporatedFromEarlierAgreement : Evidence := .unknown
  effectiveAtSharedMarker : Evidence := .unknown
  neededConsent : SpecialConsent := .unknown
  deriving Repr

def AlternativePlan.consentFor (a : AlternativePlan) (p : Phase) (c : Company) : Guard :=
  match p.dissolution with
  | .additional d => match d.cause with
    | .memberPrivateCreditorTermination _ creditor _ =>
      match a.neededConsent with
      | .creditor consent => .all [consent.matches p c a.id creditor creditorConsentSource a.agreed,
        chronology creditorConsentSource [p.trigger c,a.agreed,consent.acted]]
      | .disputed => fact creditorConsentSource "Zustimmung genau des kündigenden Privatgläubigers ist streitig" .disputed
      | _ => gap creditorConsentSource "Die andere Abwicklung benötigt die Zustimmung genau des kündigenden Privatgläubigers"
    | .memberInsolvency member _ =>
      match a.neededConsent with
      | .administrator person role consent =>
        if role.member != member || person == member || person != role.authorityHolder || role.control != .administrator ||
            role.opened.name != p.key.event then
          gap administratorConsentSource "Bestellung betrifft nicht genau den Gesellschafter und die durch seine Insolvenzeröffnung ausgelöste Auflösung"
        else .all [chronology administratorConsentSource [p.trigger c,role.opened],
          role.operatesAt c consent.acted administratorConsentSource,
          consent.matches p c a.id person administratorConsentSource a.agreed,
          chronology administratorConsentSource [p.trigger c,a.agreed,role.empowered,consent.acted]]
      | .selfAdministeredDebtor role consent =>
        if role.member != member || role.authorityHolder != member || role.control != .selfAdministration ||
            role.opened.name != p.key.event then
          gap debtorConsentSource "Anordnung der Eigenverwaltung betrifft nicht genau das zur Auflösung führende Insolvenzverfahren des Schuldners"
        else .all [chronology debtorConsentSource [p.trigger c,role.opened],
          role.operatesAt c consent.acted debtorConsentSource,
          consent.matches p c a.id member debtorConsentSource a.agreed,
          chronology debtorConsentSource [p.trigger c,a.agreed,role.empowered,consent.acted]]
      | .disputed => fact administratorConsentSource "Zustimmungsbefugnis oder Erklärung im konkreten Insolvenzverfahren ist streitig" .disputed
      | _ => gap administratorConsentSource "Zustimmung des Insolvenzverwalters oder des Schuldners bei Eigenverwaltung"
    | _ => .top
  | _ => .top

def AlternativePlan.effective (a : AlternativePlan) (p : Phase) (c : Company) : Guard :=
  if a.dissolution != p.key then gap alternativeSource "Die Abwicklungsabrede gehört nicht zu genau dieser Auflösung"
  else .all [p.applies c alternativeSource,
    .check "Konkrete andere Abwicklungsart und ihre Abrede sind bestimmt" (!a.id.isEmpty && !a.agreed.name.isEmpty),
    a.agreed.observed p.asOf "Die andere Art der Abwicklung ist tatsächlich vereinbart worden" [alternativeSource],
    chronology alternativeSource [c.formation.founded,p.trigger c,a.agreed],
    (if a.agreed.atTime < c.formation.founded.atTime then fact alternativeSource
      "Die frühere Abwicklungsabrede wurde wirksam in den Gesellschaftsvertrag aufgenommen" a.incorporatedFromEarlierAgreement
    else .top),
    (if a.agreed.atTime == p.asOf then fact alternativeSource "Diese Abrede ist bei gleicher Marke im geprüften Moment bereits wirksam"
      a.effectiveAtSharedMarker else .top),
    fact alternativeSource "Genau diese wirksame Vereinbarung der Gesellschafter regelt eine andere Art der Abwicklung"
      a.legallyOperativeAlternative,
    a.consentFor p c]

structure WindingUp where
  phase : Phase
  insolvency : CompanyInsolvency
  property : AssetInvestigation
  alternatives : Datum (Option AlternativePlan)
  allPlansRuledOutExceptThoseSupplied : Evidence := .unknown
  deriving Repr

def WindingUp.baseline (w : WindingUp) (c : Company) : Guard := .all [w.phase.applies c liquidationSource,
  w.insolvency.doesNotDisplaceLiquidation w.phase c,w.property.meetsDeletionCondition w.phase c]

def WindingUp.ordinaryLiquidation (w : WindingUp) (c : Company) : Guard := .all [w.baseline c,
  w.alternatives.checked "Konkret maßgebliche andere Abwicklungsabrede oder abschließend geprüftes Fehlen" [alternativeSource] fun
    | none => if w.allPlansRuledOutExceptThoseSupplied == .no then gap alternativeSource "Die Akte zu einer anderen Abwicklung ist unvollständig"
      else fact alternativeSource "Es ist abschließend keine wirksame Abrede über eine andere Abwicklung festgestellt"
        w.allPlansRuledOutExceptThoseSupplied
    | some a =>
      let effect := a.effective w.phase c
      if effect.established then .deny effect
      else if effect.established false && w.allPlansRuledOutExceptThoseSupplied == .yes then .deny effect
      else if effect.established false then gap alternativeSource "Neben der konkret unwirksamen Abrede sind weitere Abwicklungsabreden noch nicht geklärt"
      else effect]

def WindingUp.otherForm (w : WindingUp) (c : Company) : Guard := .all [w.baseline c,
  w.alternatives.checked "Maßgebliche andere Abwicklungsart" [alternativeSource] fun
    | some a => a.effective w.phase c
    | none => if w.allPlansRuledOutExceptThoseSupplied == .no then gap alternativeSource "Andere Abwicklungsabrede ist noch nicht abschließend geprüft"
      else .deny (fact alternativeSource "Es ist keine andere Abwicklungsart vereinbart" w.allPlansRuledOutExceptThoseSupplied)]

inductive LiquidationTopic where
  | appointingMembers | authority | instructions | operationalDuties | creditorSatisfaction
  | reimbursement | surplus | deficit | courtAppointment | registryFiling | signature
  deriving BEq, Repr

def LiquidationTopic.text : LiquidationTopic → String
  | .appointingMembers => "Berufung der Liquidatoren"
  | .authority => "Geschäftsführung und Vertretung durch Liquidatoren"
  | .instructions => "Weisungen an die Liquidatoren"
  | .operationalDuties => "Abwicklung der laufenden Geschäfte und Verwertung"
  | .creditorSatisfaction => "Vorrang der Gesellschaftsgläubiger"
  | .reimbursement => "Rückerstattung geleisteter Beiträge"
  | .surplus => "Überschussverteilung"
  | .deficit => "Ausgleich eines Fehlbetrags"
  | .courtAppointment => "Gerichtliche Berufung und Abberufung aus wichtigem Grund"
  | .registryFiling => "Anmeldungen gesetzlich einzutragender Tatsachen"
  | .signature => "Zeichnung mit Liquidationszusatz"

structure LiquidationClause where
  dissolution : GroundKey
  topic : LiquidationTopic
  provision : String
  agreed : Occurrence
  priorTermsAdoptedInThisContract : Evidence := .unknown
  validForThisParticularIssue : Evidence := .unknown
  deriving Repr

def LiquidationClause.applies (a : LiquidationClause) (c : Company) (p : Phase) (topic : LiquidationTopic) : Guard :=
  if a.dissolution != p.key || a.topic != topic then gap chapterSource "Die Klausel wurde nicht der konkreten Liquidationsfrage zugeordnet"
  else .all [
    .check "Abweichungsgegenstand und konkrete Klausel sind bestimmt" (!a.provision.isEmpty && !a.agreed.name.isEmpty),
    a.agreed.observed p.asOf "Die konkret einschlägige Klausel wurde tatsächlich vereinbart" [chapterSource],
    chronology chapterSource [c.formation.founded,p.trigger c,a.agreed],
    (if a.agreed.atTime < c.formation.founded.atTime then fact chapterSource "Früherer Klauseltext wurde in diesen Gesellschaftsvertrag übernommen"
      a.priorTermsAdoptedInThisContract else .top),
    (match topic with
    | .courtAppointment | .registryFiling | .signature =>
      .check "Die gesetzliche Verfahrens- oder Zeichnungspflicht lässt sich in dieser Frage nicht vertraglich ausschließen" false
    | _ => fact chapterSource ("Die konkret einschlägige Klausel ist für diese Liquidationsfrage wirksam: " ++ topic.text)
        a.validForThisParticularIssue)]

inductive ChapterReview where
  | statutory (dissolution : GroundKey) (topic : LiquidationTopic) (assessedAt : Tick) (allContraryTermsReviewed : Evidence)
  | derogation (clause : LiquidationClause) (allOtherTermsReviewed : Evidence)
  | unknown | disputed
  deriving Repr

def ChapterReview.statutoryFor (r : ChapterReview) (c : Company) (w : WindingUp) (topic : LiquidationTopic) : Guard := .all [
  w.ordinaryLiquidation c,
  match r with
  | .statutory ref q atTime full =>
    if ref != w.phase.key || q != topic || atTime != w.phase.asOf then gap chapterSource "Die Vertragsprüfung betrifft nicht genau diese Liquidationsfrage und Zeit"
    else if full == .no then gap chapterSource "Etwaige einschlägige Abweichungen sind noch nicht abschließend geprüft"
    else fact chapterSource ("Für die konkrete Frage ist keine wirksame vertragliche Abweichung festgestellt: " ++ topic.text) full
  | .derogation clause full =>
    let permitted := clause.applies c w.phase topic
    if permitted.established then .deny permitted
    else if permitted.established false && full == .yes then .deny permitted
    else if permitted.established false then gap chapterSource "Weitere einschlägige und wirksame Klauseln bleiben aufzuklären"
    else permitted
  | .unknown => gap chapterSource "Die gesetzliche Regel oder konkrete vertraglich zulässige Abweichung ist zu bestimmen"
  | .disputed => fact chapterSource "Abweichende gesellschaftsvertragliche Liquidationsregel ist streitig" .disputed]

def ChapterReview.contractGoverns (r : ChapterReview) (c : Company) (w : WindingUp) (topic : LiquidationTopic) : Guard := .all [
  w.ordinaryLiquidation c,
  match r with
  | .derogation clause _ => clause.applies c w.phase topic
  | .statutory ref q atTime full =>
    if ref == w.phase.key && q == topic && atTime == w.phase.asOf && full != .no then
      .deny (fact chapterSource "Die vollständige Prüfung ergibt keine wirksame vertragliche Abweichung" full)
    else gap chapterSource "Weitere einschlägige und wirksame Vertragsregel ist ungeklärt"
  | .unknown => gap chapterSource "Eine wirksame konkrete Abweichung ist noch ungeklärt"
  | .disputed => fact chapterSource "Abweichende gesellschaftsvertragliche Liquidationsregel ist streitig" .disputed]

structure MemberAt where
  company : Ref
  person : String
  assessedAt : Tick
  legalMembershipAtMarker : Evidence := .unknown
  deriving Repr

def MemberAt.atMarker (m : MemberAt) (c : Company) (atTime : Tick) (source : String) : Guard :=
  if m.company != c.formation.ref || m.assessedAt != atTime then gap source "Mitgliedschaft ist für genau diese Gesellschaft und für den maßgeblichen Zeitpunkt festzustellen"
  else .all [
    .check "Der an der Gesellschaft beteiligte Gesellschafter ist konkret bezeichnet" !m.person.isEmpty,
    c.formation.existsAt atTime,
    fact source "Die bezeichnete Person war bei diesem Vorgang Gesellschafter" m.legalMembershipAtMarker]

/-- Gesetzliche Berufung zur Liquidatorenstellung. Die Ausübung dieser Stellung durch einen Insolvenzverwalter folgt aus Absatz 2. -/
def MemberAt.calledByDefault (m : MemberAt) (c : Company) (w : WindingUp) (rule : ChapterReview) : Guard := .all [
  rule.statutoryFor c w .appointingMembers,m.atMarker c w.phase.asOf allPartnersSource]

structure AdministratorSubstitution where
  dissolution : GroundKey
  member : MemberAt
  appointment : EstateAuthority
  act : Occurrence
  membershipPlaceCoversConcreteLiquidationAct : Evidence := .unknown
  deriving Repr

def AdministratorSubstitution.actsInMembersPlace (r : AdministratorSubstitution) (c : Company) (w : WindingUp) : Guard :=
  if r.dissolution != w.phase.key || r.appointment.member != r.member.person then
    gap administratorSource "Das Verfahren und die zu ersetzende mitgliedschaftliche Liquidationsposition gehören nicht zu diesem konkreten Vorgang"
  else .all [w.ordinaryLiquidation c,
    .check "Der Bestellte ist tatsächlich Insolvenzverwalter und von der Person des Gesellschafters zu unterscheiden"
      (r.appointment.control == .administrator && r.appointment.authorityHolder != r.member.person && r.act.atTime == w.phase.asOf),
    r.member.atMarker c r.act.atTime administratorSource,
    r.act.observed w.phase.asOf "Die Rolle ist auf einen konkret bezeichneten Liquidationsvorgang bezogen" [administratorSource],
    r.appointment.operatesAt c r.act administratorSource,
    chronology administratorSource [w.phase.trigger c,r.appointment.opened,r.appointment.empowered,r.act],
    fact administratorSource "Der konkret zugeordnete Insolvenzverwalter nimmt die Liquidationsposition gerade dieses Gesellschafters wahr"
      r.membershipPlaceCoversConcreteLiquidationAct]

structure JointHeirs where
  dissolution : GroundKey
  formerMember : MemberAt
  death : Occurrence
  heirs : List String
  jointlySucceededToThisLiquidationPlace : Evidence := .unknown
  deriving Repr

def JointHeirs.mustAppoint (h : JointHeirs) (c : Company) (w : WindingUp) : Guard := .all [w.ordinaryLiquidation c,
  .check "Vorgang betrifft genau diesen verstorbenen Gesellschafter und wenigstens zwei verschiedene Miterben"
    (h.dissolution == w.phase.key && !h.death.name.isEmpty && h.heirs.length ≥ 2 && distinctPeople h.heirs &&
      !h.heirs.contains h.formerMember.person),
  h.formerMember.atMarker c h.death.atTime jointHeirsSource,
  h.death.observed w.phase.asOf "Der Erbfall dieses Gesellschafters ist vor der Prüfung der gemeinsamen Vertretung tatsächlich eingetreten" [jointHeirsSource],
  chronology jointHeirsSource [c.formation.founded,w.phase.trigger c,h.death],
  fact jointHeirsSource "Die bezeichneten Miterben verfügen gemeinschaftlich über die erfasste Liquidationsposition des verstorbenen Gesellschafters"
    h.jointlySucceededToThisLiquidationPlace]

structure CommonAppointment where
  dissolution : GroundKey
  inheritedFrom : String
  personsActingTogether : List String
  representative : String
  made : Occurrence
  allHeirsEffectivelyAppointedThisPerson : Evidence := .unknown
  madeAfterDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

def CommonAppointment.effects (r : CommonAppointment) (h : JointHeirs) (c : Company) (w : WindingUp) : Guard := .all [
  h.mustAppoint c w,
  .check "Gemeinschaftlich bestellte Vertretung betrifft dieselbe Erbfolge und sämtliche konkret zugeordneten Miterben"
    (r.dissolution == h.dissolution && r.inheritedFrom == h.formerMember.person && !r.representative.isEmpty &&
      !r.made.name.isEmpty && distinctPeople r.personsActingTogether && r.personsActingTogether.length == h.heirs.length &&
      h.heirs.all r.personsActingTogether.contains),
  r.made.observed w.phase.asOf "Die gemeinsame Bestellung ist als tatsächlich erfolgte Handlung bewiesen" [jointHeirsSource],
  chronology jointHeirsSource [c.formation.founded,w.phase.trigger c,h.death,r.made],
  ordered jointHeirsSource "Die gemeinsame Bestellung folgt auf den Erbfall" h.death r.made r.madeAfterDeathAtSharedMarker,
  fact jointHeirsSource "Die bezeichnete Person wurde von den vorhandenen, zusammen vertretenen Miterben wirksam gemeinsam bestellt"
    r.allHeirsEffectivelyAppointedThisPerson]

inductive OfficeChange where | appoint | remove
  deriving BEq, Repr

structure VotingTerms where
  dissolution : GroundKey
  action : OfficeChange
  atTime : Tick
  clause : String
  operatesForThisSociety : Evidence := .unknown
  authorizesMajorityOnThisSpecificOfficeChange : Evidence := .unknown
  clauseOnlyConcernsOrdinaryDecisions : Evidence := .unknown
  deriving Repr

def VotingTerms.doesNotCoverInDoubt (v : VotingTerms) (w : WindingUp) (c : Company) (act : OfficeChange) : Guard :=
  if v.dissolution != w.phase.key || v.atTime != w.phase.asOf || v.action != act then
    gap majoritySource "Mehrheitsprüfung ist noch nicht auf diese Gesellschaft, Zeit und konkrete Änderung des Liquidatorenamts bezogen"
  else .all [w.ordinaryLiquidation c,
    .check "Mehrheitsklausel ist konkret bezeichnet" !v.clause.isEmpty,
    fact majoritySource "Die allgemeine Mehrheitsklausel ist für genau diesen Gesellschaftsvertrag wirksam" v.operatesForThisSociety,
    (if v.authorizesMajorityOnThisSpecificOfficeChange == .disputed || v.clauseOnlyConcernsOrdinaryDecisions == .disputed ||
        (v.authorizesMajorityOnThisSpecificOfficeChange == .yes && v.clauseOnlyConcernsOrdinaryDecisions == .yes) then
      fact majoritySource "Die Reichweite der konkret geprüften Mehrheitsklausel für die Amtsänderung ist streitig" .disputed
    else if v.authorizesMajorityOnThisSpecificOfficeChange == .yes then
      .deny (fact majoritySource "Eine gerade für die geprüfte Amtsänderung wirksame Erstreckung der Mehrheitsregel ist belegt" .yes)
    else if v.authorizesMajorityOnThisSpecificOfficeChange == .no then
      fact majoritySource "Für die konkret geprüfte Amtsänderung ist die Erstreckung dieser Mehrheitsklausel ausdrücklich ausgeschlossen" .yes
    else fact majoritySource "Die Klausel betrifft im Zweifel nur gewöhnliche Beschlüsse; eine auf dieses Amt bezogene Erstreckung ist nicht festgestellt"
      v.clauseOnlyConcernsOrdinaryDecisions)]

inductive NominationBasis where
  | agreement (earlyTermsAdopted : Evidence)
  | unanimousResolution (legallyConfirmedUnanimity : Evidence)
  | majorityResolution (terms : VotingTerms) (legallyRequiredMajorityReached : Evidence)
  | unknown | disputed
  deriving Repr

structure Selection where
  dissolution : GroundKey
  nomination : String
  person : String
  decided : Occurrence
  basis : NominationBasis
  effectiveInThisLiquidationPhase : Evidence := .unknown
  alreadyEffectiveAtSharedMarker : Evidence := .unknown
  deriving Repr

def Selection.appoints (a : Selection) (w : WindingUp) (c : Company) : Guard := .all [
  w.ordinaryLiquidation c,
  .check "Berufung betrifft die konkrete Liquidation, die bestimmte Entscheidung und eine bestimmte Person"
    (a.dissolution == w.phase.key && !a.nomination.isEmpty && !a.person.isEmpty && !a.decided.name.isEmpty),
  a.decided.observed w.phase.asOf "Die zuständige vertragliche oder gesellschaftsinterne Entscheidung ist tatsächlich erfolgt" [appointedSource],
  chronology appointedSource [c.formation.founded,w.phase.trigger c,a.decided],
  (if a.decided.atTime == w.phase.asOf then fact appointedSource "Diese Berufungsentscheidung ist bei gemeinsamer Marke bereits wirksam"
    a.alreadyEffectiveAtSharedMarker else .top),
  fact appointedSource "Die Berufung zur Liquidation ist in der abgegrenzten Phase rechtlich wirksam" a.effectiveInThisLiquidationPhase,
  match a.basis with
  | .agreement adopted => if a.decided.atTime < c.formation.founded.atTime then
      fact appointedSource "Die frühere Berufungsabrede wurde wirksam in genau diesen Gesellschaftsvertrag übernommen" adopted else .top
  | .unanimousResolution unanimity => .all [
    .check "Der Beschluss wurde nach dem wirksamen Gesellschaftsvertrag gefasst" (c.formation.founded.atTime ≤ a.decided.atTime),
    fact appointedSource "Der konkrete Beschluss der zuständigen Gesellschafter war einstimmig und wirksam" unanimity]
  | .majorityResolution terms majority =>
    if terms.dissolution != a.dissolution || terms.action != .appoint || terms.atTime != a.decided.atTime then
      gap majoritySource "Die konkret benötigte Mehrheitsbefugnis ist dieser Berufungsentscheidung am Beschlusstag zuzuordnen"
    else if terms.authorizesMajorityOnThisSpecificOfficeChange == .disputed || terms.clauseOnlyConcernsOrdinaryDecisions == .disputed ||
        (terms.authorizesMajorityOnThisSpecificOfficeChange == .yes && terms.clauseOnlyConcernsOrdinaryDecisions == .yes) then
      fact majoritySource "Die Mehrheitsermächtigung ist für diese Berufung zugleich bestätigt und widerlegt" .disputed
    else if terms.clauseOnlyConcernsOrdinaryDecisions == .yes then
      .deny (fact majoritySource "Die konkret anwendbare Klausel reicht nur zur gewöhnlichen Mehrheitsentscheidung" .yes)
    else .all [
      .check "Konkrete Mehrheitsklausel und tatsächlicher Beschluss dieser Gesellschaft sind bezeichnet"
        (!terms.clause.isEmpty && c.formation.founded.atTime ≤ a.decided.atTime),
      fact majoritySource "Die ermittelte Klausel war für diese Gesellschaft am Beschlusstag wirksam" terms.operatesForThisSociety,
      fact majoritySource "Die Mehrheitsermächtigung umfasst gerade die konkret geprüfte Berufung" terms.authorizesMajorityOnThisSpecificOfficeChange,
      fact appointedSource "Die für die Berufung konkret erforderliche Mehrheit ist rechtlich erreicht" majority]
  | .unknown => gap appointedSource "Zuständige vertragliche oder beschlossene Einzelberufung"
  | .disputed => fact appointedSource "Befugnis der Berufungsentscheidung ist streitig" .disputed]

def Selection.leavesCourtRouteAvailable (a : Selection) (w : WindingUp) (c : Company) : Guard := .all [a.appoints w c,
  fact courtPreservedSource "Die gesellschaftsinterne Berufung lässt das eigenständig zu prüfende Recht aus § 736a Absatz 1 Satz 1 bestehen" .yes]

end GermanLegalLean.BGB.PartnershipLiquidationBasis
