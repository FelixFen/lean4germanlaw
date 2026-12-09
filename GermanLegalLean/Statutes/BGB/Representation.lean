import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.Representation

private def effectId := "bgb.164.1.1.effect-for-principal"
private def disclosureId := "bgb.164.1.2.express-or-apparent"
private def ownNameId := "bgb.164.2.1.undisclosed-agency"
private def receiptId := "bgb.164.3.1.representative-receipt"
private def minorId := "bgb.165.1.representative-limited-capacity"
private def mentalId := "bgb.166.1.1.mental-attribution"
private def instructionKnowledgeId := "bgb.166.2.1.instructions-principal-knowledge"
private def instructionDiligenceId := "bgb.166.2.2.instructions-principal-diligence"
private def grantId := "bgb.167.1.1.grant-and-addressee"
private def formId := "bgb.167.2.1.no-main-transaction-form"
private def endId := "bgb.168.1.underlying-relationship"
private def revocabilityId := "bgb.168.2.revocability"
private def revokeId := "bgb.168.3.revocation-addressee"
private def fictionId := "bgb.169.1.statutory-continuation-exception"
private def thirdGrantId := "bgb.170.1.third-party-grant-continuation"
private def announcementId := "bgb.171.1.1.announcement-appearance"
private def counterNoticeId := "bgb.171.2.1.same-mode-revocation"
private def documentId := "bgb.172.1.1.document-presentation"
private def documentEndId := "bgb.172.2.1.return-or-invalidated"
private def badFaithId := "bgb.173.1.knowledge-and-diligence"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

structure Occurrence where
  happened : Evidence := .unknown
  time : Option Tick := none
  deriving Repr

def Occurrence.byCutoff (o : Occurrence) (source label : String) (cutoff : Tick) : Guard :=
  .all [fact source label o.happened,
    match o.time with
    | some t => .check s!"{label} im maßgeblichen Zeitpunkt ({t} ≤ {cutoff})" (t ≤ cutoff)
    | none => fact source (label ++ " · Zeitpunkt") .unknown]

def Occurrence.known (t : Tick) : Occurrence := { happened := .yes, time := some t }

private def noEvent : Occurrence := { happened := .no }

private def inSequence (source label : String) (first second : Occurrence) : Guard :=
  match first.time, second.time with
  | some a, some b => .check (label ++ s!" ({a} ≤ {b})") (a ≤ b)
  | _, _ => fact source label .unknown

inductive Recipient where
  | representative | selectedThird | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def recipientMatches (source label : String) (recipient expected : Recipient) : Guard :=
  let e := match recipient with
    | .unknown => .unknown
    | .disputed => .disputed
    | _ => if recipient == expected then .yes else .no
  fact source label e

def permissibleRecipient (source : String) (recipient : Recipient) : Guard :=
  .any [recipientMatches source "Erklärung gegenüber der Vertretungsperson" recipient .representative,
    recipientMatches source "Erklärung gegenüber dem Dritten, dem gegenüber die Vertretung stattfinden soll"
      recipient .selectedThird]

structure PrincipalDeclaration where
  ascribedToPrincipal : Evidence := .unknown
  relatesToSelectedAuthority : Evidence := .unknown
  recipient : Recipient := .unknown
  effectiveCommunication : Occurrence := {}
  deriving Repr

def principalDeclaration (d : PrincipalDeclaration) (source label : String) (t : Tick) : Guard :=
  .all [fact source (label ++ " · dem Vollmachtgeber zurechenbare Erklärung") d.ascribedToPrincipal,
    fact source (label ++ " · Erklärung betrifft die ausgewählte Vollmacht") d.relatesToSelectedAuthority,
    d.effectiveCommunication.byCutoff source (label ++ " · erforderliches Wirksamwerden der Erklärung") t,
    permissibleRecipient source d.recipient]

structure RevocationFacts where
  previouslyGranted : Evidence := .unknown
  contraryUnderlyingRelationship : Evidence := .unknown
  declaration : PrincipalDeclaration := {}
  deriving Repr

def grantAt (grant : PrincipalDeclaration) (t : Tick) : Guard :=
  principalDeclaration grant grantId "Vollmachterteilung" t

def revocable (f : RevocationFacts) : Guard :=
  .all [fact revocabilityId "Die Vollmacht wurde erteilt" f.previouslyGranted,
    .deny (fact revocabilityId "Das zugrunde liegende Rechtsverhältnis schließt den Widerruf hier aus"
      f.contraryUnderlyingRelationship)]

def revocationAt (f : RevocationFacts) (t : Tick) : Guard :=
  .all [revocable f, principalDeclaration f.declaration revokeId "Widerruf der Vollmacht" t]

structure NoticeFacts where
  ascribedToPrincipal : Evidence := .unknown
  relatesToSelectedAuthority : Evidence := .unknown
  communicated : Occurrence := {}
  revocationSameWay : Evidence := .unknown
  revocationAttributedToPrincipal : Evidence := .unknown
  revocationTargetsThisNotice : Evidence := .unknown
  revoked : Occurrence := {}
  deriving Repr

def validNotice (n : NoticeFacts) (label : String) (t : Tick) : Guard :=
  .all [fact announcementId (label ++ " · dem Vollmachtgeber zurechenbar") n.ascribedToPrincipal,
    fact announcementId (label ++ " · ausgewählte Bevollmächtigung kundgegeben") n.relatesToSelectedAuthority,
    n.communicated.byCutoff announcementId label t]

def effectiveCounterNotice (n : NoticeFacts) (label : String) (t : Tick) : Guard :=
  .all [fact counterNoticeId (label ++ " · Widerruf dem Vollmachtgeber zurechenbar")
      n.revocationAttributedToPrincipal,
    fact counterNoticeId (label ++ " · Widerruf gerade dieser Kundgebung") n.revocationTargetsThisNotice,
    fact counterNoticeId (label ++ " · Widerruf in derselben Weise") n.revocationSameWay,
    inSequence counterNoticeId "Widerruf nicht vor dieser Kundgebung" n.communicated n.revoked,
    n.revoked.byCutoff counterNoticeId (label ++ " · Widerruf wirksam erfolgt") t]

structure DocumentFacts where
  qualifiesAsAuthorityDocument : Evidence := .unknown
  issuedByPrincipalToRepresentative : Occurrence := {}
  presentedByRepresentativeToSelectedThird : Occurrence := {}
  sameDocument : Evidence := .unknown
  returnedToPrincipal : Occurrence := {}
  declaredInvalidEffectively : Occurrence := {}
  deriving Repr

def presentedAuthorityDocument (f : DocumentFacts) (t : Tick) : Guard :=
  .all [fact documentId "Dokument ist Vollmachtsurkunde zur betrachteten Vollmacht"
      f.qualifiesAsAuthorityDocument,
    f.issuedByPrincipalToRepresentative.byCutoff documentId "Vollmachtgeber händigt dem Vertreter aus" t,
    f.presentedByRepresentativeToSelectedThird.byCutoff documentId "Vertreter legt dem betrachteten Dritten vor" t,
    fact documentId "Ausgehändigte und vorgelegte Vollmachtsurkunde sind identisch" f.sameDocument,
    inSequence documentId "Vorlage folgt der Aushändigung" f.issuedByPrincipalToRepresentative
      f.presentedByRepresentativeToSelectedThird]

def documentProtectionEnded (f : DocumentFacts) (t : Tick) : Guard :=
  .any [f.returnedToPrincipal.byCutoff documentEndId "Diese Vollmachtsurkunde ist dem Vollmachtgeber zurückgegeben" t,
    f.declaredInvalidEffectively.byCutoff documentEndId "Diese Vollmachtsurkunde ist wirksam für kraftlos erklärt" t]

inductive FictionBasis where
  | mandate | managingPartner | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure StatutoryFiction where
  basis : FictionBasis := .unknown
  mandateContinuationEstablished : Evidence := .unknown
  partnerContinuationBasisAndApplication : Evidence := .unknown
  deriving Repr

def fictionEstablished (f : StatutoryFiction) : Guard :=
  match f.basis with
  | .mandate => fact fictionId "Fortbestandsfiktion des Auftrags nach § 674 erfasst im Fall die betrachtete Auftragsvollmacht"
      f.mandateContinuationEstablished
  | .managingPartner => fact fictionId
      "Anwendbare Fortbestandsgrundlage der Gesellschaftsvollmacht ist trotz Verweisfrage zu § 729 belegt"
      f.partnerContinuationBasisAndApplication
  | .other => fact fictionId "Hier liegt keine der in § 169 bezeichneten Fortbestandsfiktionen vor" .no
  | .unknown => fact fictionId "Eine der von § 169 erfassten gesetzlichen Fiktionen ist einschlägig" .unknown
  | .disputed => fact fictionId "Eine der von § 169 erfassten gesetzlichen Fiktionen ist einschlägig" .disputed

structure PowerFacts where
  independentAuthorityAtAct : Evidence := .unknown
  withinScopeOfSelectedGrantOrAppearance : Evidence := .unknown
  grant : PrincipalDeclaration := {}
  relationshipExtinction : Occurrence := {}
  revocation : RevocationFacts := {}
  thirdPartyInformedByPrincipal : Occurrence := {}
  indicationConcernsSelectedExtinction : Evidence := .unknown
  specialNoticeToSelectedThird : NoticeFacts := {}
  publicNotice : NoticeFacts := {}
  document : DocumentFacts := {}
  fiction : StatutoryFiction := {}
  actualKnowledgeOfExtinction : Occurrence := {}
  shouldKnowExtinctionAtAct : Evidence := .unknown
  deriving Repr

def relationshipEnded (p : PowerFacts) (t : Tick) : Guard :=
  p.relationshipExtinction.byCutoff endId "Erlöschen gerade dieser Vollmacht nach ihrem Grundverhältnis" t

def extinct (p : PowerFacts) (t : Tick) : Guard :=
  .any [relationshipEnded p t, revocationAt p.revocation t]

def badFaithAt (p : PowerFacts) (source : String) (t : Tick) : Guard :=
  .any [p.actualKnowledgeOfExtinction.byCutoff source "Der Dritte kennt das Erlöschen" t,
    fact source s!"Der Dritte muss das Erlöschen bei Vornahme t={t} kennen" p.shouldKnowExtinctionAtAct]

def directPower (p : PowerFacts) (t : Tick) : Guard :=
  .any [fact effectId "Für diese Erklärung und diese Abgabe- oder Empfangsrolle besteht unabhängig belegte Vertretungsmacht"
      p.independentAuthorityAtAct,
    .all [grantAt p.grant t,
      fact effectId "Diese Erklärung und diese Abgabe- oder Empfangsrolle liegen im Umfang der Vollmacht"
        p.withinScopeOfSelectedGrantOrAppearance,
      .deny (extinct p t)]]

def thirdGrantAppearance (p : PowerFacts) (t : Tick) : Guard :=
  let indicated := .all [fact thirdGrantId "Die Anzeige des Vollmachtgebers betrifft dieses Erlöschen"
      p.indicationConcernsSelectedExtinction,
    p.thirdPartyInformedByPrincipal.byCutoff thirdGrantId "Anzeige durch den Vollmachtgeber erreichte den betrachteten Dritten" t]
  .all [grantAt p.grant t,
    recipientMatches thirdGrantId "Vollmacht gerade gegenüber diesem Dritten erteilt"
      p.grant.recipient .selectedThird, .deny indicated]

def specialAppearance (p : PowerFacts) (t : Tick) : Guard :=
  let label := "Besondere Mitteilung an den betrachteten Dritten"
  .all [validNotice p.specialNoticeToSelectedThird label t,
    .deny (effectiveCounterNotice p.specialNoticeToSelectedThird label t)]

def publicAppearance (p : PowerFacts) (t : Tick) : Guard :=
  let label := "Öffentliche Bekanntmachung"
  .all [validNotice p.publicNotice label t, .deny (effectiveCounterNotice p.publicNotice label t)]

def documentAppearance (p : PowerFacts) (t : Tick) : Guard :=
  .all [presentedAuthorityDocument p.document t, .deny (documentProtectionEnded p.document t)]

private def scopeGuard (p : PowerFacts) (source : String) : Guard :=
  fact source "Die Erklärung in dieser Rolle fällt in den Umfang der bezeichneten Erteilung oder Kundgebung"
    p.withinScopeOfSelectedGrantOrAppearance

def initialNoticePower (p : PowerFacts) (notice : Guard) (t : Tick) : Guard :=
  .all [scopeGuard p announcementId, notice, .deny (extinct p t)]

def continuingAppearance (p : PowerFacts) (appearance : Guard) (source : String) (t : Tick) : Guard :=
  .all [scopeGuard p source, appearance, extinct p t, .deny (badFaithAt p badFaithId t)]

def appearanceBarred (p : PowerFacts) (appearance : Guard) (t : Tick) : Guard :=
  .all [scopeGuard p badFaithId, appearance, extinct p t, badFaithAt p badFaithId t]

def fictionalAuthorityForThird (p : PowerFacts) (t : Tick) : Guard :=
  .all [scopeGuard p fictionId, extinct p t, fictionEstablished p.fiction, .deny (badFaithAt p fictionId t)]

def fictionBarredForThird (p : PowerFacts) (t : Tick) : Guard :=
  .all [scopeGuard p fictionId, extinct p t, fictionEstablished p.fiction, badFaithAt p fictionId t]

/-- When the third party's lack of knowledge is established, an unclassified
    internal expiry does not decide the combined outward-authority question. -/
def outwardPower (p : PowerFacts) (appearance : Guard) (source : String) (t : Tick) : Guard :=
  .all [scopeGuard p source, appearance,
    .any [.deny (extinct p t), .deny (badFaithAt p badFaithId t)]]

def powerAt (p : PowerFacts) (t : Tick) : Guard :=
  .any [directPower p t,
    outwardPower p (thirdGrantAppearance p t) thirdGrantId t,
    outwardPower p (specialAppearance p t) counterNoticeId t,
    outwardPower p (publicAppearance p t) counterNoticeId t,
    outwardPower p (documentAppearance p t) documentEndId t,
    fictionalAuthorityForThird p t]

structure ActFacts where
  time : Tick
  declarationMade : Evidence := .unknown
  foreignNameExpress : Evidence := .unknown
  foreignNameApparentFromCircumstances : Evidence := .unknown
  noIntentInOwnName : Evidence := .unknown
  representativeLimited : Evidence := .unknown
  power : PowerFacts := {}
  deriving Repr

def disclosedAgency (f : ActFacts) : Guard :=
  .any [fact disclosureId "Fremder Name ist ausdrücklich offengelegt" f.foreignNameExpress,
    fact disclosureId "Handeln in fremdem Namen ist aus den Umständen erkennbar"
      f.foreignNameApparentFromCircumstances]

def directEffect (f : ActFacts) : Guard :=
  .all [fact effectId "Die Vertretererklärung wurde abgegeben" f.declarationMade,
    disclosedAgency f, powerAt f.power f.time]

def undisclosedDisregardsOwnIntent (f : ActFacts) : Guard :=
  .all [fact ownNameId "Die Erklärung wurde abgegeben" f.declarationMade,
    .deny (disclosedAgency f),
    fact ownNameId "Der Handelnde wollte nicht im eigenen Namen erklären" f.noIntentInOwnName]

def actingMinorNoImpairment (f : ActFacts) : Guard :=
  .all [directEffect f, fact minorId "Erklärende Vertretungsperson ist beschränkt geschäftsfähig"
    f.representativeLimited]

structure ReceiptFacts where
  time : Tick
  declarationRequiresAddressingPrincipal : Evidence := .unknown
  declaredToRepresentative : Evidence := .unknown
  sufficientReception : Evidence := .unknown
  representativeLimited : Evidence := .unknown
  power : PowerFacts := {}
  deriving Repr

def representativeReceiptEffect (f : ReceiptFacts) : Guard :=
  .all [fact receiptId "Die fremde Erklärung ist gegenüber dem Vertretenen abzugeben"
      f.declarationRequiresAddressingPrincipal,
    fact receiptId "Die Erklärung erfolgte gegenüber dessen Vertreter" f.declaredToRepresentative,
    fact receiptId "Sonstige Voraussetzungen des Zugangs beim Vertreter sind für den angegebenen Zeitpunkt festgestellt"
      f.sufficientReception,
    powerAt f.power f.time]

def receivingMinorNoImpairment (f : ReceiptFacts) : Guard :=
  .all [representativeReceiptEffect f,
    fact minorId "Empfangende Vertretungsperson ist beschränkt geschäftsfähig" f.representativeLimited]

structure MindFacts where
  agencyApplicable : Evidence := .unknown
  willDefectMatters : Evidence := .unknown
  knowledgeMatters : Evidence := .unknown
  diligenceMatters : Evidence := .unknown
  powerGrantedByLegalTransaction : Evidence := .unknown
  actedBySpecificInstructions : Evidence := .unknown
  principalKnewRelevantCircumstances : Evidence := .unknown
  principalShouldKnowRelevantCircumstances : Evidence := .unknown
  diligenceEqualsKnowledgeForRule : Evidence := .unknown
  deriving Repr

def applyMentalAttribution (f : MindFacts) (label : String) (relevant : Evidence) : Guard :=
  .all [fact mentalId "Ein Vertretungsvorgang liegt im betrachteten Zusammenhang vor" f.agencyApplicable,
    fact mentalId label relevant]

def actedByPrincipalInstructions (f : MindFacts) : Guard :=
  .all [fact mentalId "Ein Vertretungsvorgang liegt vor" f.agencyApplicable,
    fact instructionKnowledgeId "Die Vertretungsmacht wurde durch Rechtsgeschäft erteilt"
      f.powerGrantedByLegalTransaction,
    fact instructionKnowledgeId "Der Vertreter handelte nach bestimmten Weisungen des Vollmachtgebers"
      f.actedBySpecificInstructions]

def principalKnowledgeBarsDefense (f : MindFacts) : Guard :=
  .all [actedByPrincipalInstructions f,
    fact instructionKnowledgeId "Kenntnis ist für die betrachtete Folge erheblich" f.knowledgeMatters,
    fact instructionKnowledgeId "Vollmachtgeber kannte selbst genau diese Umstände"
      f.principalKnewRelevantCircumstances]

def principalDiligenceBarsDefense (f : MindFacts) : Guard :=
  .all [actedByPrincipalInstructions f,
    fact instructionDiligenceId "Kenntnis ist für die betrachtete Folge erheblich" f.knowledgeMatters,
    fact instructionDiligenceId "Vollmachtgeber musste genau diese Umstände kennen"
      f.principalShouldKnowRelevantCircumstances,
    fact instructionDiligenceId "Die maßgebliche Rechtsfolge stellt Kennenmüssen der Kenntnis gleich"
      f.diligenceEqualsKnowledgeForRule]

inductive Finding where
  | grant | independentForm | underlyingEnd | revocable | revocation
  | impliedDisclosure | directEffect | undisclosed | representativeReceipt | limitedCapacityNoImpairment
  | willDefectAtRepresentative | knowledgeAtRepresentative | diligenceAtRepresentative
  | principalKnowledgeBar | principalDiligenceBar
  | thirdGrantContinues | specialAnnouncement | publicAnnouncement
  | specialAnnouncementContinues | publicAnnouncementContinues | sameModeRevocation
  | documentPresented | documentInitialAuthority | documentContinues | documentProtectionEnded
  | appearanceKnowledgeBar | fictionContinues | fictionKnowledgeBar
  deriving BEq, DecidableEq, Repr

def Finding.text : Finding → String
  | .grant => "Vollmacht durch Erklärung an den erfassten Empfänger erteilt"
  | .independentForm => "Die Form des Hauptgeschäfts ist nach § 167 Absatz 2 keine Anforderung an die Vollmachtserklärung"
  | .underlyingEnd => "Die Vollmacht ist nach ihrem zugrunde liegenden Rechtsverhältnis erloschen"
  | .revocable => "Die bezeichnete Vollmacht kann widerrufen werden"
  | .revocation => "Der Widerruf dieser Vollmacht ist zu diesem Zeitpunkt wirksam"
  | .impliedDisclosure => "Fremdnamigkeit ist aus den Umständen oder ausdrücklicher Erklärung erkennbar"
  | .directEffect => "Die Vertretererklärung wirkt im geprüften Vertretungsausschnitt unmittelbar für und gegen den Vertretenen"
  | .undisclosed => "Bei nicht erkennbarer Fremdnamigkeit bleibt fehlender Eigenhandlungswille außer Betracht"
  | .representativeReceipt => "Der Empfang beim empfangszuständigen Vertreter wird dem Vertretenen zugerechnet"
  | .limitedCapacityNoImpairment => "Beschränkte Geschäftsfähigkeit der Vertretungsperson beeinträchtigt die Erklärung für sich genommen nicht"
  | .willDefectAtRepresentative => "Für den erheblichen Willensmangel ist die Vertretungsperson maßgeblich"
  | .knowledgeAtRepresentative => "Für erhebliche Kenntnis gilt grundsätzlich die Person des Vertreters"
  | .diligenceAtRepresentative => "Für erhebliches Kennenmüssen gilt grundsätzlich die Person des Vertreters"
  | .principalKnowledgeBar => "Der Vollmachtgeber kann sich bei Befolgung seiner Weisung wegen eigener Kenntnis nicht auf Unkenntnis des Vertreters berufen"
  | .principalDiligenceBar => "Gleichgestelltes Kennenmüssen des Vollmachtgebers schließt die Berufung auf Unkenntnis aus"
  | .thirdGrantContinues => "Dem Dritten gegenüber erklärte Vollmacht wirkt ihm gegenüber nach § 170 fort"
  | .specialAnnouncement => "Besondere Mitteilung begründet Vertretungsmacht gegenüber dem betrachteten Dritten"
  | .publicAnnouncement => "Öffentliche Bekanntmachung begründet Vertretungsmacht gegenüber jedem Dritten"
  | .specialAnnouncementContinues => "Besondere Mitteilung trägt fortdauernde Vertretungsmacht gegenüber diesem Dritten"
  | .publicAnnouncementContinues => "Öffentliche Bekanntmachung trägt fortdauernde Vertretungsmacht gegenüber Dritten"
  | .sameModeRevocation => "Die bezeichnete Kundgebung ist in derselben Weise widerrufen worden"
  | .documentPresented => "Aushändigung und Vorlage der Vollmachtsurkunde stehen der besonderen Mitteilung gleich"
  | .documentInitialAuthority => "Die Vollmachtsurkunde trägt Vertretungsmacht gegenüber dem Empfänger der Vorlage"
  | .documentContinues => "Die Vollmachtsurkunde trägt fortdauernde Vertretungsmacht gegenüber diesem Dritten"
  | .documentProtectionEnded => "Rückgabe oder wirksame Kraftloserklärung beendet die Wirkung dieser Urkunde"
  | .appearanceKnowledgeBar => "Der Fortdauerweg scheitert nach § 173 an Kenntnis oder Kennenmüssen des Dritten beim Geschäft"
  | .fictionContinues => "Die belegte gesetzliche Fortbestandsfiktion bleibt im geprüften Umfang zugunsten des Dritten wirksam"
  | .fictionKnowledgeBar => "Kenntnis oder Kennenmüssen des Dritten sperrt nach § 169 die Wirkung der Fortbestandsfiktion zu seinen Gunsten"

private def branch (subject id : String) (sources : List String) (outcome : Finding) (guard : Guard)
    (eventAt : Option Tick := none) : Branch Finding := { id, sources, subject, outcome, guard, eventAt }

def grantBranches (subject : String) (p : PowerFacts) (t : Tick) : List (Branch Finding) :=
  [branch subject "r-grant" [grantId] .grant (grantAt p.grant t) p.grant.effectiveCommunication.time,
    branch subject "r-grant-independent-form" [formId, grantId] .independentForm (grantAt p.grant t),
    branch subject "r-underlying-end" [endId] .underlyingEnd (relationshipEnded p t) p.relationshipExtinction.time,
    branch subject "r-revocable" [revocabilityId] .revocable (revocable p.revocation),
    branch subject "r-revocation" [revokeId, revocabilityId, grantId] .revocation (revocationAt p.revocation t)
      p.revocation.declaration.effectiveCommunication.time]

def appearanceBranches (subject : String) (p : PowerFacts) (t : Tick) : List (Branch Finding) :=
  let third := thirdGrantAppearance p t
  let special := specialAppearance p t
  let public := publicAppearance p t
  let document := documentAppearance p t
  [branch subject "r-third-grant-continues" [thirdGrantId, badFaithId, endId, revokeId] .thirdGrantContinues
      (continuingAppearance p third thirdGrantId t),
    branch subject "r-special-announcement" [announcementId, counterNoticeId] .specialAnnouncement
      (initialNoticePower p special t) p.specialNoticeToSelectedThird.communicated.time,
    branch subject "r-public-announcement" [announcementId, counterNoticeId] .publicAnnouncement
      (initialNoticePower p public t) p.publicNotice.communicated.time,
    branch subject "r-special-notice-continues" [announcementId, counterNoticeId, badFaithId] .specialAnnouncementContinues
      (continuingAppearance p special counterNoticeId t),
    branch subject "r-public-notice-continues" [announcementId, counterNoticeId, badFaithId] .publicAnnouncementContinues
      (continuingAppearance p public counterNoticeId t),
    branch subject "r-special-notice-revoked" [counterNoticeId] .sameModeRevocation
      (effectiveCounterNotice p.specialNoticeToSelectedThird "Besondere Mitteilung" t) p.specialNoticeToSelectedThird.revoked.time,
    branch subject "r-public-notice-revoked" [counterNoticeId] .sameModeRevocation
      (effectiveCounterNotice p.publicNotice "Öffentliche Bekanntmachung" t) p.publicNotice.revoked.time,
    branch subject "r-document-presented" [documentId] .documentPresented
      (presentedAuthorityDocument p.document t) p.document.presentedByRepresentativeToSelectedThird.time,
    branch subject "r-document-authority" [documentId, documentEndId] .documentInitialAuthority
      (initialNoticePower p document t),
    branch subject "r-document-continues" [documentId, documentEndId, badFaithId] .documentContinues
      (continuingAppearance p document documentEndId t),
    branch subject "r-document-ended" [documentEndId] .documentProtectionEnded (documentProtectionEnded p.document t),
    branch subject "r-appearance-knowledge-bar" [badFaithId, thirdGrantId, counterNoticeId, documentEndId] .appearanceKnowledgeBar
      (appearanceBarred p (.any [third, special, public, document]) t) t,
    branch subject "r-fiction-continues" [fictionId] .fictionContinues (fictionalAuthorityForThird p t) t,
    branch subject "r-fiction-knowledge-bar" [fictionId] .fictionKnowledgeBar (fictionBarredForThird p t) t]

def actBranches (subject : String) (f : ActFacts) : List (Branch Finding) :=
  [branch subject "r-disclosed" [disclosureId] .impliedDisclosure
      (.all [fact effectId "Die Erklärung wurde abgegeben" f.declarationMade, disclosedAgency f]) f.time,
    branch subject "r-direct-effect" [effectId, disclosureId] .directEffect (directEffect f) f.time,
    branch subject "r-undisclosed" [ownNameId, disclosureId] .undisclosed (undisclosedDisregardsOwnIntent f) f.time,
    branch subject "r-acting-minor" [minorId, effectId] .limitedCapacityNoImpairment (actingMinorNoImpairment f) f.time]

def receiptBranches (subject : String) (f : ReceiptFacts) : List (Branch Finding) :=
  [branch subject "r-representative-receipt" [receiptId, effectId] .representativeReceipt
      (representativeReceiptEffect f) f.time,
    branch subject "r-receiving-minor" [minorId, receiptId] .limitedCapacityNoImpairment
      (receivingMinorNoImpairment f) f.time]

def mindBranches (subject : String) (f : MindFacts) : List (Branch Finding) :=
  [branch subject "r-will-defect-attribution" [mentalId] .willDefectAtRepresentative
      (applyMentalAttribution f "Willensmangel beeinflusst die betrachtete Rechtsfolge" f.willDefectMatters),
    branch subject "r-knowledge-attribution" [mentalId] .knowledgeAtRepresentative
      (applyMentalAttribution f "Kenntnis beeinflusst die betrachtete Rechtsfolge" f.knowledgeMatters),
    branch subject "r-diligence-attribution" [mentalId] .diligenceAtRepresentative
      (applyMentalAttribution f "Kennenmüssen beeinflusst die betrachtete Rechtsfolge" f.diligenceMatters),
    branch subject "r-principal-knowledge" [instructionKnowledgeId] .principalKnowledgeBar
      (principalKnowledgeBarsDefense f),
    branch subject "r-principal-diligence" [instructionKnowledgeId, instructionDiligenceId] .principalDiligenceBar
      (principalDiligenceBarsDefense f)]

theorem diligenceBlocksAppearanceContinuation (p : PowerFacts) (appearance : Guard)
    (source : String) (t : Tick) (diligence : p.shouldKnowExtinctionAtAct = .yes) :
    (continuingAppearance p appearance source t).established = false := by
  simp [continuingAppearance, badFaithAt, fact, diligence, Guard.fact, Guard.deny, Guard.all, Guard.any,
    Guard.established]

theorem deniedDisclosureBlocksDirectEffect (f : ActFacts) (explicit : f.foreignNameExpress = .no)
    (apparent : f.foreignNameApparentFromCircumstances = .no) : (directEffect f).established = false := by
  simp [directEffect, disclosedAgency, fact, explicit, apparent, Guard.fact, Guard.all, Guard.any, Guard.established]

private def noDeclaration : PrincipalDeclaration := {
  ascribedToPrincipal := .no, relatesToSelectedAuthority := .no,
  recipient := .other, effectiveCommunication := noEvent }

private def noNotice : NoticeFacts := {
  ascribedToPrincipal := .no, relatesToSelectedAuthority := .no, communicated := noEvent,
  revocationSameWay := .no, revocationAttributedToPrincipal := .no,
  revocationTargetsThisNotice := .no, revoked := noEvent }

private def noDocument : DocumentFacts := {
  qualifiesAsAuthorityDocument := .no, issuedByPrincipalToRepresentative := noEvent,
  presentedByRepresentativeToSelectedThird := noEvent, sameDocument := .no,
  returnedToPrincipal := noEvent, declaredInvalidEffectively := noEvent }

/-- Closed synthetic dockets. Omitted input in the public data types remains unknown. -/
private def closedPower : PowerFacts := {
  independentAuthorityAtAct := .no, withinScopeOfSelectedGrantOrAppearance := .yes,
  grant := noDeclaration, relationshipExtinction := noEvent,
  revocation := { declaration := noDeclaration }, thirdPartyInformedByPrincipal := noEvent,
  indicationConcernsSelectedExtinction := .no,
  specialNoticeToSelectedThird := noNotice, publicNotice := noNotice, document := noDocument,
  fiction := { basis := .other }, actualKnowledgeOfExtinction := noEvent, shouldKnowExtinctionAtAct := .no }

private def informedDeclaration (recipient : Recipient) (t : Tick) : PrincipalDeclaration := {
  ascribedToPrincipal := .yes, relatesToSelectedAuthority := .yes,
  recipient, effectiveCommunication := .known t }

private def innerGrant : PowerFacts := { closedPower with grant := informedDeclaration .representative 4 }

private def grantWrongPerson : PowerFacts := { closedPower with grant := informedDeclaration .other 4 }

private def activeRevocation (recipient : Recipient) (time : Tick) : RevocationFacts := {
  previouslyGranted := .yes, contraryUnderlyingRelationship := .no,
  declaration := informedDeclaration recipient time }

private def innerErloschen : PowerFacts := { innerGrant with relationshipExtinction := .known 8 }

private def revocationToRepresentative : PowerFacts := {
  innerGrant with revocation := activeRevocation .representative 8 }

private def revocationToThird : PowerFacts := {
  innerGrant with revocation := activeRevocation .selectedThird 8 }

private def invalidRevocationRecipient : PowerFacts := {
  innerGrant with revocation := activeRevocation .other 8 }

private def revocationExcluded : PowerFacts := {
  revocationToRepresentative with revocation := {
    revocationToRepresentative.revocation with contraryUnderlyingRelationship := .yes } }

private def laterRevocation : PowerFacts := { innerGrant with revocation := activeRevocation .representative 12 }

private def directAction (p : PowerFacts) : ActFacts := {
  time := 10, declarationMade := .yes, foreignNameExpress := .yes,
  foreignNameApparentFromCircumstances := .no, noIntentInOwnName := .yes,
  representativeLimited := .no, power := p }

private def implicitAction : ActFacts := {
  directAction innerGrant with
  foreignNameExpress := .no, foreignNameApparentFromCircumstances := .yes }

private def undisclosedAction : ActFacts := {
  implicitAction with foreignNameApparentFromCircumstances := .no }

private def disclosureOpen : ActFacts := {
  implicitAction with foreignNameApparentFromCircumstances := .unknown }

private def outsideScope : PowerFacts := { innerGrant with withinScopeOfSelectedGrantOrAppearance := .no }

private def actionByMinor : ActFacts := { directAction innerGrant with representativeLimited := .yes }

private def limitedReception : ReceiptFacts := {
  time := 10, declarationRequiresAddressingPrincipal := .yes, declaredToRepresentative := .yes,
  sufficientReception := .yes, representativeLimited := .yes, power := innerGrant }

private def outOfScopeReception : ReceiptFacts := { limitedReception with power := outsideScope }

private def openReception : ReceiptFacts := { limitedReception with sufficientReception := .unknown }

private def mindOrdinary : MindFacts := {
  agencyApplicable := .yes, willDefectMatters := .yes, knowledgeMatters := .yes, diligenceMatters := .yes,
  powerGrantedByLegalTransaction := .yes, actedBySpecificInstructions := .no,
  principalKnewRelevantCircumstances := .yes, principalShouldKnowRelevantCircumstances := .yes,
  diligenceEqualsKnowledgeForRule := .yes }

private def knownByPrincipal : MindFacts := { mindOrdinary with actedBySpecificInstructions := .yes }

private def oughtKnownByPrincipal : MindFacts := {
  knownByPrincipal with principalKnewRelevantCircumstances := .no }

private def notEquivalentDiligence : MindFacts := {
  oughtKnownByPrincipal with diligenceEqualsKnowledgeForRule := .no }

private def principalKnowledgeOpen : MindFacts := {
  knownByPrincipal with principalKnewRelevantCircumstances := .unknown }

private def instructionsWithoutLegalGrant : MindFacts := {
  knownByPrincipal with powerGrantedByLegalTransaction := .no }

private def mandateFiction : PowerFacts := {
  innerErloschen with fiction := { basis := .mandate, mandateContinuationEstablished := .yes } }

private def mandateFictionKnown : PowerFacts := {
  mandateFiction with actualKnowledgeOfExtinction := .known 9 }

private def mandateFictionShouldKnow : PowerFacts := {
  mandateFiction with shouldKnowExtinctionAtAct := .yes }

private def partnerFictionOpen : PowerFacts := {
  innerErloschen with fiction := { basis := .managingPartner } }

private def outerGrant : PowerFacts := {
  innerErloschen with grant := informedDeclaration .selectedThird 4 }

private def outerGrantNotified : PowerFacts := {
  outerGrant with thirdPartyInformedByPrincipal := .known 9, indicationConcernsSelectedExtinction := .yes }

private def outerGrantNotifiedLater : PowerFacts := {
  outerGrantNotified with thirdPartyInformedByPrincipal := .known 12 }

private def outerGrantKnown : PowerFacts := { outerGrant with actualKnowledgeOfExtinction := .known 9 }

private def outerGrantKnownLater : PowerFacts := { outerGrant with actualKnowledgeOfExtinction := .known 12 }

private def outerGrantShouldKnow : PowerFacts := { outerGrant with shouldKnowExtinctionAtAct := .yes }

private def outerGrantKnowledgeOpen : PowerFacts := { outerGrant with actualKnowledgeOfExtinction := {} }

private def certifiedNotice : NoticeFacts := {
  noNotice with ascribedToPrincipal := .yes, relatesToSelectedAuthority := .yes, communicated := .known 5 }

private def specialNotice : PowerFacts := { closedPower with specialNoticeToSelectedThird := certifiedNotice }

private def publicNoticeBeforeEnd : PowerFacts := { closedPower with publicNotice := certifiedNotice }

private def specialNoticeAfterEnd : PowerFacts := {
  specialNotice with grant := innerGrant.grant, relationshipExtinction := .known 8 }

private def publicNoticeAfterEnd : PowerFacts := {
  publicNoticeBeforeEnd with grant := innerGrant.grant, relationshipExtinction := .known 8 }

private def noticeEndOpen : PowerFacts := { specialNotice with grant := innerGrant.grant, relationshipExtinction := {} }

private def revokedNotice (sameWay : Evidence) : NoticeFacts := {
  certifiedNotice with
  revocationSameWay := sameWay, revocationAttributedToPrincipal := .yes,
  revocationTargetsThisNotice := .yes, revoked := .known 9 }

private def wrongModeRevocation : PowerFacts := {
  specialNoticeAfterEnd with specialNoticeToSelectedThird := revokedNotice .no }

private def sameModeRevocation : PowerFacts := {
  specialNoticeAfterEnd with specialNoticeToSelectedThird := revokedNotice .yes }

private def publicKnownExpiry : PowerFacts := { publicNoticeAfterEnd with actualKnowledgeOfExtinction := .known 9 }

private def certifiedDocument : DocumentFacts := {
  noDocument with
  qualifiesAsAuthorityDocument := .yes, issuedByPrincipalToRepresentative := .known 4,
  presentedByRepresentativeToSelectedThird := .known 7, sameDocument := .yes }

private def documentInitial : PowerFacts := { closedPower with document := certifiedDocument }

private def documentUnpresented : PowerFacts := {
  documentInitial with document := { certifiedDocument with presentedByRepresentativeToSelectedThird := noEvent } }

private def documentWrongIdentity : PowerFacts := {
  documentInitial with document := { certifiedDocument with sameDocument := .no } }

private def documentContinues : PowerFacts := {
  documentInitial with grant := innerGrant.grant, relationshipExtinction := .known 8 }

private def documentReturned : PowerFacts := {
  documentContinues with document := { certifiedDocument with returnedToPrincipal := .known 9 } }

private def documentInvalid : PowerFacts := {
  documentContinues with document := { certifiedDocument with declaredInvalidEffectively := .known 9 } }

private def documentInvalidLater : PowerFacts := {
  documentContinues with document := { certifiedDocument with declaredInvalidEffectively := .known 12 } }

private def documentThirdShouldKnow : PowerFacts := { documentContinues with shouldKnowExtinctionAtAct := .yes }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem disclosureAndScopeCases :
    (directEffect (directAction innerGrant)).established = true ∧
    (directEffect implicitAction).established = true ∧
    (directEffect undisclosedAction).established = false ∧
    (undisclosedDisregardsOwnIntent undisclosedAction).established = true ∧
    (directEffect (directAction outsideScope)).established = false ∧
    unresolved (directEffect disclosureOpen) = true := by decide

theorem receiptAndMinorCases :
    (representativeReceiptEffect limitedReception).established = true ∧
    (receivingMinorNoImpairment limitedReception).established = true ∧
    (actingMinorNoImpairment actionByMinor).established = true ∧
    (representativeReceiptEffect outOfScopeReception).established = false ∧
    unresolved (representativeReceiptEffect openReception) = true := by decide

theorem knowledgeAndInstructionCases :
    (applyMentalAttribution mindOrdinary "Willensmangel erheblich" mindOrdinary.willDefectMatters).established = true ∧
    (applyMentalAttribution mindOrdinary "Kenntnis erheblich" mindOrdinary.knowledgeMatters).established = true ∧
    (applyMentalAttribution mindOrdinary "Kennenmüssen erheblich" mindOrdinary.diligenceMatters).established = true ∧
    (principalKnowledgeBarsDefense mindOrdinary).established = false ∧
    (principalKnowledgeBarsDefense knownByPrincipal).established = true ∧
    (principalDiligenceBarsDefense oughtKnownByPrincipal).established = true ∧
    (principalDiligenceBarsDefense notEquivalentDiligence).established = false ∧
    (principalKnowledgeBarsDefense instructionsWithoutLegalGrant).established = false ∧
    unresolved (principalKnowledgeBarsDefense principalKnowledgeOpen) = true := by decide

theorem grantAndRevocationCases :
    (grantAt innerGrant.grant 10).established = true ∧
    (grantAt outerGrant.grant 10).established = true ∧
    (grantAt grantWrongPerson.grant 10).established = false ∧
    (relationshipEnded innerErloschen 10).established = true ∧
    (directPower innerErloschen 10).established = false ∧
    (revocationAt revocationToRepresentative.revocation 10).established = true ∧
    (revocationAt revocationToThird.revocation 10).established = true ∧
    (revocationAt invalidRevocationRecipient.revocation 10).established = false ∧
    (directPower revocationToRepresentative 10).established = false ∧
    (directPower revocationExcluded 10).established = true ∧
    (directPower laterRevocation 10).established = true := by decide

theorem fictionalContinuationCases :
    (fictionalAuthorityForThird mandateFiction 10).established = true ∧
    (fictionBarredForThird mandateFictionKnown 10).established = true ∧
    (fictionBarredForThird mandateFictionShouldKnow 10).established = true ∧
    (appearanceBarred mandateFictionKnown .bottom 10).established = false ∧
    unresolved (fictionalAuthorityForThird partnerFictionOpen 10) = true := by decide

theorem outerGrantTimingAndKnowledgeCases :
    (continuingAppearance outerGrant (thirdGrantAppearance outerGrant 10) thirdGrantId 10).established = true ∧
    (powerAt outerGrantNotified 10).established = false ∧
    (powerAt outerGrantNotifiedLater 10).established = true ∧
    (appearanceBarred outerGrantKnown (thirdGrantAppearance outerGrantKnown 10) 10).established = true ∧
    (powerAt outerGrantKnownLater 10).established = true ∧
    (powerAt outerGrantShouldKnow 10).established = false ∧
    unresolved (powerAt outerGrantKnowledgeOpen 10) = true := by decide

theorem announcementCases :
    (initialNoticePower specialNotice (specialAppearance specialNotice 10) 10).established = true ∧
    (initialNoticePower publicNoticeBeforeEnd (publicAppearance publicNoticeBeforeEnd 10) 10).established = true ∧
    (continuingAppearance specialNoticeAfterEnd (specialAppearance specialNoticeAfterEnd 10)
      counterNoticeId 10).established = true ∧
    (continuingAppearance publicNoticeAfterEnd (publicAppearance publicNoticeAfterEnd 10)
      counterNoticeId 10).established = true ∧
    (powerAt noticeEndOpen 10).established = true ∧
    (powerAt wrongModeRevocation 10).established = true ∧
    (powerAt sameModeRevocation 10).established = false ∧
    (appearanceBarred publicKnownExpiry (publicAppearance publicKnownExpiry 10) 10).established = true := by decide

theorem documentCases :
    (presentedAuthorityDocument documentInitial.document 10).established = true ∧
    (powerAt documentUnpresented 10).established = false ∧
    (powerAt documentWrongIdentity 10).established = false ∧
    (powerAt documentContinues 10).established = true ∧
    (powerAt documentReturned 10).established = false ∧
    (powerAt documentInvalid 10).established = false ∧
    (powerAt documentInvalidLater 10).established = true ∧
    (appearanceBarred documentThirdShouldKnow (documentAppearance documentThirdShouldKnow 10) 10).established = true := by decide

private def reported (rs : List (Branch Finding)) (outcome : Finding) : Bool :=
  rs.any fun b => b.outcome == outcome && b.supported

theorem exportedFindingsWitnessed :
    reported (actBranches "Erklärung" actionByMinor) .limitedCapacityNoImpairment = true ∧
    reported (receiptBranches "Erklärung" limitedReception) .representativeReceipt = true ∧
    reported (appearanceBranches "Vollmacht" outerGrant 10) .thirdGrantContinues = true ∧
    reported (appearanceBranches "Vollmacht" mandateFictionKnown 10) .appearanceKnowledgeBar = false ∧
    reported (appearanceBranches "Vollmacht" mandateFictionKnown 10) .fictionKnowledgeBar = true ∧
    reported (appearanceBranches "Vollmacht" sameModeRevocation 10) .sameModeRevocation = true := by decide

private def demo (id description : String) (time : Option Tick) (bs : List (Branch Finding))
    (issues : List String := []) : PackageCase :=
  { id, description, asOf := time, findings := bs.map (Branch.map Finding.text), issues }

private def actCase (id text : String) (f : ActFacts) : PackageCase :=
  demo id text f.time (actBranches "Willenserklärung E" f ++
    grantBranches "Vollmacht V" f.power f.time ++ appearanceBranches "Vollmacht V" f.power f.time)

private def receiptCase (id text : String) (f : ReceiptFacts) : PackageCase :=
  demo id text f.time (receiptBranches "Empfang der Willenserklärung E" f ++
    grantBranches "Empfangsvollmacht V" f.power f.time ++ appearanceBranches "Empfangsvollmacht V" f.power f.time)

private def powerCase (id text : String) (p : PowerFacts) (issues : List String := []) : PackageCase :=
  demo id text (some 10) (actBranches "Willenserklärung E" (directAction p) ++
    grantBranches "Vollmacht V" p 10 ++ appearanceBranches "Vollmacht V" p 10) issues

private def mindCase (id text : String) (f : MindFacts) : PackageCase :=
  demo id text none (mindBranches "Rechtsfolge der Willenserklärung E" f)

def package : Package := {
  id := "representation", title := "Vertretungswirkung, Vollmacht und Rechtsschein nach §§ 164–173 BGB", cases := [
    actCase "REP-ACT-EXPRESS" "Die Erklärung erfolgt ausdrücklich im Namen des Vertretenen und innerhalb der zuvor dem Vertreter erteilten Vollmacht." (directAction innerGrant),
    actCase "REP-ACT-IMPLICIT" "Die Umstände ergeben das Handeln für den Vertretenen innerhalb der Vollmacht." implicitAction,
    actCase "REP-ACT-HIDDEN" "Ein Fremdhandlungswille tritt nach außen nicht hervor. Der Handelnde wollte auch nicht im eigenen Namen erklären." undisclosedAction,
    powerCase "REP-POWER-OUT" "Die fragliche Vertretererklärung liegt außerhalb der erteilten Vollmacht." outsideScope,
    actCase "REP-DISCLOSURE-OPEN" "Ob die Umstände die Fremdnamigkeit erkennbar machen, bleibt ungeklärt." disclosureOpen,
    actCase "REP-ACT-MINOR" "Die vertretende Person ist beschränkt geschäftsfähig und erklärt wirksam im Vertretungsausschnitt." actionByMinor,
    receiptCase "REP-RECEIVING-MINOR" "Eine für den Vertretenen bestimmte Erklärung geht dessen beschränkt geschäftsfähigem Empfangsvertreter zu." limitedReception,
    receiptCase "REP-RECEIVING-OUT" "Der Erklärende wendet sich an den Vertreter. Dessen Vollmacht umfasst den Empfang dieser Erklärung nicht." outOfScopeReception,
    receiptCase "REP-RECEIVING-OPEN" "Die Empfangsvollmacht umfasst die Erklärung. Ihr erforderlicher Empfang beim Vertreter ist noch ungeklärt." openReception,
    mindCase "REP-MIND-ORDINARY" "Willensmangel, Kenntnis und Kennenmüssen sind im gewählten Tatbestand erheblich. Bestimmte Vollmachtgeberweisungen wurden nicht befolgt." mindOrdinary,
    mindCase "REP-MIND-INSTRUCTED" "Der rechtsgeschäftlich bevollmächtigte Vertreter befolgt die bestimmten Weisungen des Vollmachtgebers, der die erheblichen Umstände selbst kennt." knownByPrincipal,
    mindCase "REP-MIND-DILIGENCE" "Der Vollmachtgeber muss den einschlägigen Umstand kennen. Die anzuwendende Norm stellt Kennenmüssen der Kenntnis gleich." oughtKnownByPrincipal,
    mindCase "REP-MIND-DILIGENCE-DIFFERENT" "Der Vollmachtgeber hätte den Umstand erkennen müssen. Im konkreten Tatbestand wird Kennenmüssen nicht gleichgestellt." notEquivalentDiligence,
    mindCase "REP-MIND-OPEN" "Handeln nach Weisung und rechtsgeschäftliche Vollmacht stehen fest. Die Kenntnis des Vollmachtgebers ist offen." principalKnowledgeOpen,
    mindCase "REP-MIND-LEGAL-AUTHORITY" "Die Vertretungsmacht beruht ausschließlich auf Gesetz. Eine rechtsgeschäftliche Erteilung fehlt." instructionsWithoutLegalGrant,
    powerCase "REP-GRANT-WRONG-THIRD" "Die Vollmachtserklärung richtet sich nur an einen anderen als den Vertreter oder den vorgesehenen Dritten." grantWrongPerson,
    powerCase "REP-END-RELATIONSHIP" "Aus dem bezeichneten Grundverhältnis folgt das Erlöschen der Vollmacht bei t=8." innerErloschen,
    powerCase "REP-REVOKE-REPRESENTATIVE" "Das Grundverhältnis dauert fort, schließt den Widerruf nicht aus und der Widerruf geht der Vertretungsperson bei t=8 zu." revocationToRepresentative,
    powerCase "REP-REVOKE-THIRD" "Die widerrufliche Vollmacht wird durch Erklärung gegenüber dem vorgesehenen Dritten bei t=8 widerrufen." revocationToThird,
    powerCase "REP-REVOKE-WRONG-THIRD" "Der Vollmachtgeber erklärt den Widerruf ausschließlich gegenüber einem anderen Dritten." invalidRevocationRecipient,
    powerCase "REP-REVOKE-EXCLUDED" "Das maßgebliche Grundverhältnis schließt den gewöhnlichen Widerruf im konkreten Fall aus." revocationExcluded,
    powerCase "REP-REVOKE-LATE" "Der Widerruf wird erst bei t=12 wirksam. Bewertet wird die Erklärung bei t=10." laterRevocation,
    powerCase "REP-FICTION" "Die Auftragsvollmacht ist erloschen und die einschlägige Fortbestandsfiktion nach § 674 ist belegt. Der Dritte kennt das Erlöschen nicht und muss es nicht kennen." mandateFiction,
    powerCase "REP-FICTION-KNOWS" "Die Fortbestandsfiktion ist belegt. Der Dritte kennt das Erlöschen bereits bei t=9." mandateFictionKnown,
    powerCase "REP-FICTION-DILIGENCE" "Die Fortbestandsfiktion ist belegt. Der Dritte muss das Erlöschen bei Vornahme des Geschäfts kennen." mandateFictionShouldKnow,
    powerCase "REP-FICTION-PARTNER-OPEN" "Für die erloschene Gesellschaftsvollmacht fehlt ein abgeklärter gesetzlicher Fortbestand." partnerFictionOpen
      ["§ 169 nennt § 729. Der gepinnte § 729 enthält Auflösungsgründe. § 730 Absatz 1 Satz 3 regelt einen eng begrenzten Fortbestand. Die Bedeutung der Verweisung für den konkreten Fall bleibt zu prüfen."],
    powerCase "REP-OUTER-GRANT" "Die Vollmacht wurde dem betrachteten Dritten erklärt. Nach dem Erlöschen fehlt eine Anzeige, Kenntnis und Kennenmüssen sind verneint." outerGrant,
    powerCase "REP-OUTER-INDICATED" "Der Vollmachtgeber zeigt diesem Dritten das Erlöschen rechtzeitig bei t=9 an." outerGrantNotified,
    powerCase "REP-OUTER-INDICATED-LATE" "Die Anzeige gegenüber diesem Dritten wird erst bei t=12 wirksam." outerGrantNotifiedLater,
    powerCase "REP-OUTER-KNOWS" "Der Dritte kennt das Erlöschen vor dem Geschäft trotz ausbleibender Anzeige." outerGrantKnown,
    powerCase "REP-OUTER-KNOWS-LATE" "Der Dritte erfährt das Erlöschen erst nach dem Geschäft bei t=12. Kennenmüssen beim Geschäft ist verneint." outerGrantKnownLater,
    powerCase "REP-OUTER-DILIGENCE" "Der Dritte muss das Erlöschen bei Vornahme des Geschäfts kennen." outerGrantShouldKnow,
    powerCase "REP-OUTER-KNOWLEDGE-OPEN" "Bei unerledigter Anzeige ist die tatsächliche Kenntnis des Dritten beim Geschäft ungeklärt." outerGrantKnowledgeOpen,
    powerCase "REP-SPECIAL-NOTICE" "Der Vollmachtgeber hat die Bevollmächtigung gegenüber diesem Dritten besonders mitgeteilt." specialNotice,
    powerCase "REP-PUBLIC-NOTICE" "Der Vollmachtgeber hat die Bevollmächtigung öffentlich bekanntgemacht." publicNoticeBeforeEnd,
    powerCase "REP-SPECIAL-CONTINUES" "Die besonders mitgeteilte Vollmacht ist im Innenverhältnis erloschen. Ihr Widerruf in gleicher Weise fehlt und der Dritte ist gutgläubig." specialNoticeAfterEnd,
    powerCase "REP-PUBLIC-CONTINUES" "Die öffentlich bekanntgemachte Vollmacht ist im Innenverhältnis erloschen. Ein Widerruf der Bekanntmachung fehlt, der Dritte ist gutgläubig." publicNoticeAfterEnd,
    powerCase "REP-NOTICE-END-OPEN" "Die Kundgebung ist belegt und besteht fort. Ob die erteilte Innenvollmacht erloschen ist, bleibt offen. Der gute Glaube des Dritten ist belegt." noticeEndOpen,
    powerCase "REP-NOTICE-WRONG-MODE" "Die besondere Mitteilung wurde lediglich in anderer Weise zurückgenommen." wrongModeRevocation,
    powerCase "REP-NOTICE-SAME-MODE" "Die besondere Mitteilung wurde in derselben Weise wirksam widerrufen." sameModeRevocation,
    powerCase "REP-PUBLIC-KNOWLEDGE" "Die öffentliche Kundgebung ist noch unberichtigt. Der Dritte kennt das Erlöschen beim Geschäft." publicKnownExpiry,
    powerCase "REP-DOCUMENT" "Der Vollmachtgeber händigt dem Vertreter eine Vollmachtsurkunde aus, die dieser dem betrachteten Dritten vorlegt." documentInitial,
    powerCase "REP-DOCUMENT-NOT-PRESENTED" "Der Vertreter erhält die Vollmachtsurkunde, legt sie dem Dritten jedoch ausdrücklich nicht vor." documentUnpresented,
    powerCase "REP-DOCUMENT-OTHER" "Die vorgelegte Urkunde ist ausdrücklich nicht die vom Vollmachtgeber ausgehändigte Vollmachtsurkunde." documentWrongIdentity,
    powerCase "REP-DOCUMENT-CONTINUES" "Die vorgelegte Urkunde ist weder zurückgegeben noch für kraftlos erklärt. Der Dritte bleibt gutgläubig." documentContinues,
    powerCase "REP-DOCUMENT-RETURNED" "Die Vollmachtsurkunde ist bei t=9 dem Vollmachtgeber zurückgegeben worden." documentReturned,
    powerCase "REP-DOCUMENT-INVALID" "Die rechtlich wirksame Kraftloserklärung der Vollmachtsurkunde ist bei t=9 eingetreten." documentInvalid,
    powerCase "REP-DOCUMENT-INVALID-LATE" "Die Kraftloserklärung wird erst bei t=12 und damit nach Vornahme des Geschäfts wirksam." documentInvalidLater,
    powerCase "REP-DOCUMENT-DILIGENCE" "Die Vollmachtsurkunde ist noch unzurückgegeben. Der Dritte muss das Erlöschen dennoch beim Geschäft kennen." documentThirdShouldKnow] }

end GermanLegalLean.BGB.Representation
