import GermanLegalLean.Statutes.BGB.AdultCareAppointment

namespace GermanLegalLean.BGB.AdultCareDutiesAndWishes

open AdultCareAppointment

private def legalWorkId := "bgb.1821.1.1.perform-necessary-legal-work"
private def supportSelfId := "bgb.1821.1.2.support-self-handling-and-limit-representation"
private def selfDirectionId := "bgb.1821.2.1.enable-life-directed-by-wishes"
private def establishWishesId := "bgb.1821.2.2.ascertain-wishes"
private def followWishesId := "bgb.1821.2.3.follow-and-help-implement-applicable-wishes"
private def priorWishesId := "bgb.1821.2.4.earlier-wishes-unless-abandoned"
private def dangerId := "bgb.1821.3.1.1.danger-with-illness-related-inability"
private def unreasonableId := "bgb.1821.3.1.2.unreasonable-to-carer"
private def presumedWillId := "bgb.1821.4.1.determine-and-implement-presumed-will"
private def indiciaId := "bgb.1821.4.2.earlier-statements-beliefs-and-values"
private def opportunityId := "bgb.1821.4.3.close-relatives-and-trusted-persons-heard"
private def contactId := "bgb.1821.5.1.contact-impression-and-discussion"
private def restoreAbilityId := "bgb.1821.6.1.promote-restoration-or-improvement"
private def disclosureId := "bgb.1822.1.disclosure-of-personal-circumstances-on-request"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def gap (source label : String) : Guard := fact source label .unknown

private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y => if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke ist offen")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source (label ++ " · Zeitlicher Bezug ist festgestellt")

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"care-duty-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure Matter where
  office : Scope.Facts
  area : Area
  question : String
  audience : String := ""
  inExactAssignedScope : Evidence := .unknown
  deriving Repr

def Matter.context (f : Matter) : CaseRef := f.office.order.context

def Matter.covered (f : Matter) (source : String) : Guard := .all [f.office.active source,
  .check "Die betrachtete Angelegenheit ist im Verfahren eigenständig bezeichnet" !f.question.isEmpty,
  (match f.area with
  | .express decision => f.office.explicitAuthority decision
  | _ => f.office.assignment f.area source),
  fact source "Die konkrete Angelegenheit fällt in den sachlich zugewiesenen Bereich" f.inExactAssignedScope]

def Matter.carerEvent (f : Matter) (event : CaseEvent) (source label : String) : Guard := .all [
  event.forSubject f.context f.office.order.holder f.question source label f.context.asOf,
  before source "Vorgang liegt beim oder nach dem Wirksamwerden der zugeordneten Bestellung"
    f.office.effectTime event.event.time false]

def Matter.carerAct (f : Matter) (event : CaseEvent) (recipient source label : String) : Guard := .all [
  f.carerEvent event source label, event.forRecipient recipient source]

structure Activity where
  matter : Matter
  requiredToHandleLegally : Evidence := .unknown
  caseAllowsSelfHandlingWithSupport : Evidence := .unknown
  exerciseOfRepresentationNeeded : Evidence := .unknown
  actualSupport : CaseEvent := {}
  actualRepresentation : CaseEvent := {}
  counterpart : String := ""
  deriving Repr

def Activity.legalWorkOwed (f : Activity) : Guard := .all [f.matter.covered legalWorkId,
  fact legalWorkId "Tätigkeit ist für die rechtliche Besorgung genau dieser Angelegenheit erforderlich" f.requiredToHandleLegally]

def Activity.supportOwed (f : Activity) : Guard := .all [f.matter.covered supportSelfId,
  fact supportSelfId "Selbstbesorgung kann im konkreten Umfang durch rechtliche Unterstützung gefördert werden"
    f.caseAllowsSelfHandlingWithSupport]

def Activity.supportProvided (f : Activity) : Guard := .all [f.supportOwed,
  f.matter.carerAct f.actualSupport f.matter.context.person supportSelfId
    "Rechtliche Unterstützung zur eigenständigen Besorgung tatsächlich erbracht"]

def Activity.useInternallyJustified (f : Activity) : Guard := .all [f.matter.covered supportSelfId,
  fact supportSelfId "Gebrauch der Vertretungsmacht ist in diesem Umfang zur rechtlichen Besorgung erforderlich"
    f.exerciseOfRepresentationNeeded]

def Activity.unnecessaryUse (f : Activity) : Guard := .all [f.matter.covered supportSelfId,
  absent supportSelfId "Gebrauch der Vertretungsmacht ist in diesem Umfang erforderlich" f.exerciseOfRepresentationNeeded,
  f.matter.carerAct f.actualRepresentation f.counterpart supportSelfId
    "Konkrete rechtsgeschäftliche oder verfahrensbezogene Vertretung ist festgestellt"]

def Activity.findings (f : Activity) : List (Branch String) :=
  [branch f.matter.question "necessary-legal-work-required" [legalWorkId]
    "Der Betreuer hat die im konkreten Bereich notwendige rechtliche Tätigkeit vorzunehmen."
    f.legalWorkOwed,
   branch f.matter.question "support-for-own-legal-decisions-required" [supportSelfId]
    "Der Betreuer hat die eigenständige rechtliche Besorgung im festgestellten Umfang zu unterstützen."
    f.supportOwed,
   branch f.matter.question "support-for-own-legal-decisions-provided" [supportSelfId]
    "Rechtliche Unterstützung bei der Eigenbesorgung wurde im bezeichneten Fall geleistet."
    f.supportProvided f.actualSupport.event.time,
   branch f.matter.question "actual-use-of-representation-internally-justified" [supportSelfId]
    "Der Gebrauch der Vertretungsmacht ist im geprüften Aufgabenbereich nach § 1821 Absatz 1 im betreuungsrechtlichen Innenverhältnis erforderlich."
    f.useInternallyJustified,
   branch f.matter.question "unnecessary-use-occurred" [supportSelfId]
    "Im geprüften Aufgabenbereich wurde vertreten, obwohl die Erforderlichkeit für diese konkrete Handlung verneint ist."
    f.unnecessaryUse f.actualRepresentation.event.time]

namespace Wishes

inductive Direction where
  | supportsQuestion | opposesQuestion | unknown | disputed
  deriving BEq, Repr

def Direction.is (f : Direction) (wanted : Direction) (source label : String) : Guard := fact source label
  (match f with | .unknown => .unknown | .disputed => .disputed | known => if known == wanted then .yes else .no)

structure Declared where
  position : Direction
  expressed : CaseEvent := {}
  expresslyRelatesToThisAudience : Evidence := .unknown
  visiblyAbandoned : Evidence := .unknown
  deriving Repr

inductive Dossier where
  | declared (wish : Declared)
  | cannotAscertain (appropriateInquiryShown : Evidence)
  | unknown | disputed
  deriving Repr

structure Exceptions where
  substantialRiskToPerson : Evidence := .unknown
  substantialRiskToAssets : Evidence := .unknown
  cannotRecognizeRisk : Evidence := .unknown
  cannotActOnRecognition : Evidence := .unknown
  incapabilityCausedByIllnessOrDisability : Evidence := .unknown
  unreasonableForThisCarer : Evidence := .unknown
  deriving Repr

inductive IndiciumKind where
  | previousExpression | ethicalConviction | religiousConviction | personalValues | other
  deriving Repr

def IndiciumKind.description : IndiciumKind → String
  | .previousExpression => "frühere Äußerung"
  | .ethicalConviction => "ethische Überzeugung"
  | .religiousConviction => "religiöse Überzeugung"
  | .personalValues => "persönliche Wertvorstellung"
  | .other => "weiterer persönlicher Anhaltspunkt"

structure Indicium where
  kind : IndiciumKind
  id : String
  about : String
  established : Evidence := .unknown
  deriving Repr

structure Presumed where
  position : Direction
  assessment : CaseEvent := {}
  indicators : List Indicium := []
  earlierStatementsConsidered : Evidence := .unknown
  ethicalOrReligiousConvictionsConsidered : Evidence := .unknown
  personalValuesConsidered : Evidence := .unknown
  conclusionLegallyJustifiedForThisAudience : Evidence := .unknown
  deriving Repr

structure Review where
  matter : Matter
  wishes : Dossier
  exceptions : Exceptions := {}
  presumed : Option Presumed := none
  otherWishesDefinitivelyUnascertainable : Evidence := .unknown
  deriving Repr

def Review.selfDirectionOwed (f : Review) : Guard := f.matter.covered selfDirectionId

def Review.wishesNeedInquiry (f : Review) : Guard := f.matter.covered establishWishesId

def Review.wishRecorded (f : Review) (w : Declared) (source : String) : Guard := .all [
  f.matter.covered source,
  w.expressed.forSubject f.matter.context f.matter.context.person f.matter.question source
    "Ein konkreter Wunsch der betreuten Person wurde zum bezeichneten Gegenstand geäußert" f.matter.context.asOf,
  (if f.matter.audience.isEmpty then .top else
    fact source "Der Wunsch betrifft genau den bestimmten Empfänger der in Frage stehenden Handlung" w.expresslyRelatesToThisAudience),
  .any [w.position.is .supportsQuestion source "Wunsch richtet sich auf die bezeichnete Handlung",
    w.position.is .opposesQuestion source "Wunsch richtet sich gegen die bezeichnete Handlung"]]

def Review.applicableWish (f : Review) : Guard :=
  match f.wishes with
  | .declared w => .all [f.wishRecorded w followWishesId,
    absent followWishesId "Die betreute Person hält an diesem Wunsch erkennbar nicht mehr fest" w.visiblyAbandoned]
  | .cannotAscertain inquiry =>
    match inquiry with
    | .yes => fact followWishesId "Ein einschlägiger Wunsch ist nach angemessener Ermittlung feststellbar" .no
    | .no | .unknown => gap followWishesId "Ermittlung dieses Wunsches ist abgeschlossen"
    | .disputed => fact followWishesId "Ermittlungsbefund zum feststellbaren Wunsch ist streitig" .disputed
  | .unknown => gap followWishesId "Konkreter Wunsch der betreuten Person ist ermittelt"
  | .disputed => fact followWishesId "Der konkrete Wunsch ist streitig" .disputed

def Review.earlierWishRetained (f : Review) : Guard := .all [f.applicableWish,
  match f.wishes with
  | .declared w => before priorWishesId "Wunsch wurde vor dem Beginn der wirksamen Bestellung geäußert"
    w.expressed.event.time f.matter.office.effectTime
  | _ => gap priorWishesId "Vor der maßgeblichen Bestellung geäußerter Wunsch ist belegt"]

def Review.dangerException (f : Review) : Guard := .all [f.applicableWish,
  .any [fact dangerId "Umsetzung gerade dieses Wunsches würde die Person erheblich gefährden" f.exceptions.substantialRiskToPerson,
    fact dangerId "Umsetzung gerade dieses Wunsches würde das Vermögen erheblich gefährden" f.exceptions.substantialRiskToAssets],
  .any [fact dangerId "Die betreute Person kann die konkrete Gefahr nicht erkennen" f.exceptions.cannotRecognizeRisk,
    fact dangerId "Die betreute Person kann nicht nach ihrer Einsicht in diese Gefahr handeln" f.exceptions.cannotActOnRecognition],
  fact dangerId "Die konkret festgestellte Unfähigkeit beruht auf einer Krankheit oder Behinderung"
    f.exceptions.incapabilityCausedByIllnessOrDisability]

def Review.unreasonablenessException (f : Review) : Guard := .all [f.applicableWish,
  fact unreasonableId "Dem Betreuer ist das Entsprechen gerade dieses Wunsches nach dem Rechtsbefund nicht zuzumuten"
    f.exceptions.unreasonableForThisCarer]

def Review.followingOwed (f : Review) : Guard := .all [f.applicableWish,
  .deny f.dangerException, .deny f.unreasonablenessException]

def Review.followableWishSupports (f : Review) : Guard := .all [f.followingOwed,
  match f.wishes with
  | .declared w => w.position.is .supportsQuestion followWishesId "Zu beachtender Wunsch befürwortet diese Handlung"
  | _ => gap followWishesId "Zu beachtender Wunsch befürwortet gerade die in Frage stehende Handlung"]

def Review.wishUnascertainable (f : Review) : Guard :=
  match f.wishes with
  | .cannotAscertain inquiry =>
    match inquiry with
    | .yes => fact presumedWillId "Konkreter Wunsch bleibt nach angemessener Ermittlung nicht feststellbar" .yes
    | .no | .unknown => gap presumedWillId "Nichtfeststellbarkeit nach abgeschlossener Aufklärung ist festgestellt"
    | .disputed => fact presumedWillId "Die Durchführung der nötigen Aufklärung ist streitig" .disputed
  | .declared w => .all [f.wishRecorded w presumedWillId,
    fact presumedWillId "Der gefundene Wunsch wird erkennbar nicht mehr aufrechterhalten" w.visiblyAbandoned,
    fact presumedWillId "Auch nach Prüfung ist kein anderer einschlägiger Wunsch feststellbar" f.otherWishesDefinitivelyUnascertainable]
  | .unknown => gap presumedWillId "Nichtfeststellbarkeit eines Wunsches nach erforderlicher Aufklärung ist festgestellt"
  | .disputed => fact presumedWillId "Feststellbarkeit des einschlägigen Wunsches ist streitig" .disputed

def Review.presumedWillInquiryOwed (f : Review) : Guard := .all [f.matter.covered presumedWillId,
  .any [f.wishUnascertainable, f.dangerException]]

def Review.relevantIndiciaConsidered (f : Review) (p : Presumed) : Guard := .all [f.presumedWillInquiryOwed,
  fact indiciaId "Frühere Äußerungen wurden geprüft und einschlägige Aussagen berücksichtigt" p.earlierStatementsConsidered,
  fact indiciaId "Ethische oder religiöse Überzeugungen wurden geprüft und einschlägige Befunde berücksichtigt"
    p.ethicalOrReligiousConvictionsConsidered,
  fact indiciaId "Sonstige persönliche Wertvorstellungen wurden geprüft und einschlägige Befunde berücksichtigt"
    p.personalValuesConsidered]

def Review.establishedPresumedWill (f : Review) : Guard := .all [f.presumedWillInquiryOwed,
  match f.presumed with
  | some p => .all [f.relevantIndiciaConsidered p,
    f.matter.carerEvent p.assessment presumedWillId "Rechtliche Feststellung zum mutmaßlichen Willen liegt vor",
    .any (p.indicators.map fun i => .all [
      .check "Konkreter Anhaltspunkt ist benannt und für genau diese Frage zugeordnet" (!i.id.isEmpty && i.about == f.matter.question),
      fact presumedWillId s!"Anhaltspunkt {i.id} ({i.kind.description}) ist für diese Frage rechtlich festgestellt" i.established]),
    .any [p.position.is .supportsQuestion presumedWillId "Mutmaßlicher Wille befürwortet diese Handlung",
      p.position.is .opposesQuestion presumedWillId "Mutmaßlicher Wille wendet sich gegen diese Handlung"],
    fact presumedWillId "Die Schlussfolgerung aus den Anhaltspunkten ist im Sachverhalt für genau diese Handlung rechtlich eingeordnet"
      p.conclusionLegallyJustifiedForThisAudience]
  | none => gap presumedWillId "Konkrete Anhaltspunkte und rechtlich begründeter mutmaßlicher Wille sind vorgelegt"]

def Review.presumedWillSupports (f : Review) : Guard := .all [f.establishedPresumedWill,
  match f.presumed with
  | some p => p.position.is .supportsQuestion presumedWillId "Mutmaßlicher Wille befürwortet die konkret untersuchte Handlung"
  | none => gap presumedWillId "Der rechtlich bestimmte mutmaßliche Wille befürwortet die konkret untersuchte Handlung"]

structure Opportunity where
  review : Review
  person : String
  closeRelative : Evidence := .unknown
  otherwiseTrusted : Evidence := .unknown
  invite : CaseEvent := {}
  legallyJustifiedDeparture : Evidence := .unknown
  deriving Repr

def Opportunity.shouldHear (f : Opportunity) : Guard := .all [f.review.presumedWillInquiryOwed,
  .check "Naher Angehöriger oder Vertrauensperson ist eigenständig bezeichnet und vom Betreuten verschieden"
    (!f.person.isEmpty && f.person != f.review.matter.context.person),
  .any [fact opportunityId "Die Person ist naher Angehöriger der betreuten Person" f.closeRelative,
    fact opportunityId "Die Person ist eine andere Vertrauensperson der betreuten Person" f.otherwiseTrusted]]

def Opportunity.priorToCompletion (f : Opportunity) : Guard :=
  let ascertainment := "Abschluss genau dieser Willensermittlung in der maßgeblichen Betreuungsakte"
  match f.review.presumed with
  | some p =>
    let completion := f.review.matter.carerEvent p.assessment opportunityId ascertainment
    if completion.established then
      .all [completion, before opportunityId "Gelegenheit liegt vor Abschluss der rechtlichen Ermittlung"
        f.invite.event.time p.assessment.event.time]
    else if (completion.gaps.any (·.evidence == .disputed)) then fact opportunityId ascertainment .disputed
    else gap opportunityId ascertainment
  | none => gap opportunityId ascertainment

def Opportunity.invited (f : Opportunity) : Guard := .all [f.shouldHear,
  f.review.matter.carerAct f.invite f.person opportunityId
    "Die konkret betroffene Person erhielt für diese Willensermittlung Gelegenheit zur Äußerung",
  f.priorToCompletion]

def Opportunity.departureEstablished (f : Opportunity) : Guard := .all [f.shouldHear,
  fact opportunityId "Ein rechtlich begründetes Abweichen von der Sollvorschrift ist festgestellt" f.legallyJustifiedDeparture]

def Opportunity.findings (f : Opportunity) : List (Branch String) :=
  [branch f.person "close-or-trusted-person-should-get-opportunity" [opportunityId]
      "Bei dieser Willensermittlung soll die bezeichnete Person Gelegenheit zur Äußerung erhalten."
      f.shouldHear,
   branch f.person "opportunity-to-be-heard-provided" [opportunityId]
      "Der bezeichneten Person wurde rechtzeitig Gelegenheit zur Äußerung gegeben."
      f.invited f.invite.event.time,
   branch f.person "departure-from-hearing-soll-established" [opportunityId]
      "Für diesen Vorgang wurde eine rechtlich begründete Abweichung von der Sollvorschrift festgestellt."
      f.departureEstablished]

def Review.findings (f : Review) : List (Branch String) :=
  let subject := f.matter.question
  [branch subject "self-direction-according-to-wishes-required" [selfDirectionId]
     "Die rechtliche Besorgung muss im geprüften Aufgabenkreis eine Lebensgestaltung entsprechend den Wünschen im Rahmen der Möglichkeiten unterstützen."
     f.selfDirectionOwed,
   branch subject "ascertain-the-persons-wishes" [establishWishesId]
     "Der Betreuer hat die einschlägigen Wünsche für die konkrete Angelegenheit festzustellen."
     f.wishesNeedInquiry,
   branch subject "follow-and-support-implementation" [followWishesId]
     "Dem festgestellten Wunsch ist zu entsprechen. Der Betreuer hat seine Umsetzung rechtlich zu unterstützen."
     f.followingOwed,
   branch subject "unabandoned-pre-appointment-wish" [priorWishesId]
     "Der frühere Wunsch ist auch nach Beginn der Betreuung zu berücksichtigen."
     f.earlierWishRetained,
   branch subject "serious-risk-plus-illness-related-inability" [dangerId]
     "Das Entsprechen gerade dieses Wunsches ist im geprüften Umfang wegen erheblicher Gefahr und ursächlich festgestellter fehlender Einsicht oder Handlungsmöglichkeit ausgeschlossen."
     f.dangerException,
   branch subject "wish-unreasonable-for-carer" [unreasonableId]
     "Die Pflicht zur Umsetzung des betreffenden Wunsches entfällt wegen festgestellter Unzumutbarkeit."
     f.unreasonablenessException,
   branch subject "determine-and-implement-presumed-will" [presumedWillId]
     "Der Betreuer muss den mutmaßlichen Willen ermitteln und ihm Geltung verschaffen."
     f.presumedWillInquiryOwed,
   branch subject "presumed-will-from-concrete-indicia" [presumedWillId, indiciaId]
     "Der mutmaßliche Wille ist für die bezeichnete Angelegenheit aus konkreten Anhaltspunkten rechtlich eingeordnet."
     f.establishedPresumedWill (f.presumed.bind (·.assessment.event.time))]

end Wishes

structure Practice where
  matter : Matter
  contact : CaseEvent := {}
  contactMeetsNeed : Evidence := .unknown
  impression : CaseEvent := {}
  impressionsRegular : Evidence := .unknown
  discussion : CaseEvent := {}
  opportunitiesToRestore : Evidence := .unknown
  opportunitiesToImprove : Evidence := .unknown
  contribution : CaseEvent := {}
  contributionUsesRelevantOpportunity : Evidence := .unknown
  deriving Repr

def Practice.contactRequired (f : Practice) : Guard := f.matter.covered contactId

def Practice.requiredContactMaintained (f : Practice) : Guard := .all [f.contactRequired,
  f.matter.carerAct f.contact f.matter.context.person contactId
    "Der Betreuer hat die Person in der maßgeblichen Betreuungsphase persönlich kontaktiert",
  fact contactId "Der konkret erforderliche Umfang des persönlichen Kontakts ist eingehalten" f.contactMeetsNeed]

def Practice.regularImpressionObtained (f : Practice) : Guard := .all [f.contactRequired,
  f.matter.carerEvent f.impression contactId "Betreuer hat sich im rechtlich geprüften Zeitraum einen persönlichen Eindruck verschafft",
  fact contactId "Die Zeitpunkte und Umstände genügen der gesetzlich erforderlichen Regelmäßigkeit" f.impressionsRegular]

def Practice.matterDiscussed (f : Practice) : Guard := .all [f.contactRequired,
  f.matter.carerAct f.discussion f.matter.context.person contactId
    "Diese Angelegenheit wurde mit der betreuten Person tatsächlich besprochen"]

def Practice.promoteAbilityOwed (f : Practice) : Guard := .all [f.matter.covered restoreAbilityId,
  .any [fact restoreAbilityId "Es besteht eine für die konkrete Lebenssituation geeignete Möglichkeit zur Wiederherstellung"
      f.opportunitiesToRestore,
    fact restoreAbilityId "Es besteht eine für die konkrete Lebenssituation geeignete Möglichkeit zur Verbesserung"
      f.opportunitiesToImprove]]

def Practice.contributionMade (f : Practice) : Guard := .all [f.promoteAbilityOwed,
  f.matter.carerEvent f.contribution restoreAbilityId
    "Ein rechtlich beachtlicher Beitrag zur Nutzung der konkreten Möglichkeit ist belegt",
  fact restoreAbilityId "Der Beitrag betrifft genau die Möglichkeit, eigene Angelegenheiten besser zu besorgen"
    f.contributionUsesRelevantOpportunity]

def Practice.findings (f : Practice) : List (Branch String) :=
  let subject := f.matter.question
  [branch subject "contact-impression-and-discussion-required" [contactId]
    "Persönlicher Kontakt im erforderlichen Umfang, regelmäßiger persönlicher Eindruck und Besprechung der Angelegenheiten sind Pflichten der Betreuung."
    f.contactRequired,
   branch subject "required-contact-maintained" [contactId]
    "Der im Fall erforderliche persönliche Kontakt wurde gehalten."
    f.requiredContactMaintained f.contact.event.time,
   branch subject "regular-personal-impression" [contactId]
    "Der Betreuer hat sich einen regelmäßigen persönlichen Eindruck verschafft."
    f.regularImpressionObtained f.impression.event.time,
   branch subject "particular-matter-discussed" [contactId]
    "Die konkret bezeichnete Angelegenheit wurde mit der betreuten Person besprochen."
    f.matterDiscussed f.discussion.event.time,
   branch subject "support-restoration-or-improvement-required" [restoreAbilityId]
    "Der Betreuer muss im Aufgabenkreis dazu beitragen, die festgestellte Möglichkeit zur Wiederherstellung oder Verbesserung der Fähigkeit zur Eigenbesorgung zu nutzen."
    f.promoteAbilityOwed,
   branch subject "contribution-to-ability-observed" [restoreAbilityId]
    "Der Betreuer hat einen im Fall qualifizierten Beitrag zur Nutzung der Möglichkeit erbracht."
    f.contributionMade f.contribution.event.time]

namespace Disclosure

structure Review where
  will : Wishes.Review
  requester : String
  personalCircumstances : Evidence := .unknown
  closeRelative : Evidence := .unknown
  trustedPerson : Evidence := .unknown
  request : CaseEvent := {}
  reasonableForCarer : Evidence := .unknown
  supply : CaseEvent := {}
  supplyHasExactRequestedExtent : Evidence := .unknown
  deriving Repr

def Review.exactRequest (f : Review) : Guard :=
  let m := f.will.matter
  .all [m.covered disclosureId,
    .check "Willensbefund und Ersuchen betreffen exakt die Auskunft an diese bezeichnete Person"
      (!f.requester.isEmpty && f.requester != m.context.person && f.requester == m.audience),
    fact disclosureId "Gegenstand der begehrten Auskunft sind persönliche Lebensumstände der betreuten Person"
      f.personalCircumstances,
    .any [fact disclosureId "Die anfragende Person ist ein nahestehender Angehöriger" f.closeRelative,
      fact disclosureId "Die anfragende Person ist eine andere Vertrauensperson" f.trustedPerson],
    f.request.forSubject m.context f.requester m.question disclosureId
      "Die gesetzlich bezeichnete persönliche Auskunft wurde konkret verlangt" m.context.asOf,
    f.request.forRecipient m.office.order.holder disclosureId,
    before disclosureId "Auskunftsverlangen richtet sich an den im Zeitpunkt zuständigen Betreuer"
      m.office.effectTime f.request.event.time false]

def Review.compatibleWithWill (f : Review) : Guard := .all [f.exactRequest,
  .any [f.will.followableWishSupports, f.will.presumedWillSupports]]

def Review.owed (f : Review) : Guard := .all [f.compatibleWithWill,
  fact disclosureId "Die konkrete Auskunft ist dem Betreuer im verlangten Umfang zumutbar" f.reasonableForCarer]

def Review.given (f : Review) : Guard := .all [f.owed,
  f.will.matter.carerAct f.supply f.requester disclosureId
    "Auskunft zu den genau bezeichneten persönlichen Lebensumständen wurde an diese Person erteilt",
  before disclosureId "Auskunft wurde beim oder nach dem zugeordneten Verlangen erteilt"
    f.request.event.time f.supply.event.time false,
  fact disclosureId "Erteilte Auskunft hat genau den für dieses Verlangen geprüften Umfang" f.supplyHasExactRequestedExtent]

def Review.findings (f : Review) : List (Branch String) :=
  let subject := f.will.matter.question
  [branch subject "qualifying-personal-information-request" [disclosureId]
    "Eine nahestehende oder vertraute Person verlangt die konkret bezeichnete Auskunft zu den persönlichen Lebensumständen."
    f.exactRequest f.request.event.time,
   branch subject "disclosure-compatible-with-exact-will" [disclosureId]
    "Die Auskunft in genau diesem Umfang und an diese Person entspricht dem einschlägigen zu beachtenden Wunsch oder mutmaßlichen Willen."
    f.compatibleWithWill,
   branch subject "disclosure-owed-to-relative-or-trusted-person" [disclosureId]
    "Der Betreuer hat dem bezeichneten Empfänger die konkret begehrte und ihm zumutbare Auskunft zu erteilen."
    f.owed f.request.event.time,
   branch subject "requested-disclosure-given-in-scope" [disclosureId]
    "Die im geprüften Umfang geschuldete Auskunft wurde dem bezeichneten Empfänger erteilt."
    f.given f.supply.event.time]

end Disclosure

namespace Examples
open KinshipAndParentage (Event)

private def ctx : CaseRef := ⟨"Verfahren W82", "Alex", 140⟩
private def court := "Betreuungsgericht R"
private def carer := "Svea"
private def area : Area := .ordinary "Persönliche und rechtliche Angelegenheiten L4"
private def topic := "Rechtlich unterstützte Gestaltung des Wohnalltags A81"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def appointment : CourtOrder := {
  context := ctx, court, reference := "Bestellung B17", holder := carer,
  issued := event "ERLASS B17" court "Akte" "Bestellung B17" 40, appointsThisHolderInThisCase := .yes,
  notice := .ordinary (event "BEKANNTGABE B17" court carer "Bestellung B17" 50) }
private def office : Scope.Facts := {
  order := appointment, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨{ ctx with asOf := 40 }, court, appointment.reference, appointment.issued.eventId, some 49, .yes⟩,
  stillOperativeInThisCase := .yes }
private def matter : Matter := ⟨office, area, topic, "", .yes⟩

private def activeSupport : Activity := {
  matter, requiredToHandleLegally := .yes, caseAllowsSelfHandlingWithSupport := .yes,
  exerciseOfRepresentationNeeded := .no, actualSupport := event "UNTERSTÜTZUNG S6" carer ctx.person topic 61,
  actualRepresentation := event "VERTRETUNGHANDLUNG V9" carer "Dritte Stelle" topic 63, counterpart := "Dritte Stelle" }

private def earlierWish : Wishes.Declared := {
  position := .supportsQuestion, expressed := event "WUNSCH W2" ctx.person "Vertrauensperson" topic 36,
  visiblyAbandoned := .no }
private def safe : Wishes.Exceptions := {
  substantialRiskToPerson := .no, substantialRiskToAssets := .no, cannotRecognizeRisk := .no,
  cannotActOnRecognition := .no, incapabilityCausedByIllnessOrDisability := .no, unreasonableForThisCarer := .no }
private def retained : Wishes.Review := {
  matter, wishes := .declared earlierWish, exceptions := safe }
private def danger : Wishes.Exceptions := {
  substantialRiskToPerson := .yes, substantialRiskToAssets := .unknown, cannotRecognizeRisk := .no,
  cannotActOnRecognition := .yes, incapabilityCausedByIllnessOrDisability := .yes, unreasonableForThisCarer := .no }
private def legallyPresumed (question : String) : Wishes.Presumed := {
  position := .supportsQuestion, assessment := event "MUTMASSLICHER WILLE M1" carer "Akte" question 102,
  indicators := [⟨.personalValues, "Anhaltspunkt T7", question, .yes⟩,
    ⟨.previousExpression, "Anhaltspunkt E3", question, .yes⟩],
  earlierStatementsConsidered := .yes, ethicalOrReligiousConvictionsConsidered := .yes,
  personalValuesConsidered := .yes, conclusionLegallyJustifiedForThisAudience := .yes }
private def dangerousWish : Wishes.Review := { retained with
  exceptions := danger, presumed := some { legallyPresumed topic with position := .opposesQuestion } }
private def incompleteWish : Wishes.Review := { retained with wishes := .cannotAscertain .no }
private def notAscertainable : Wishes.Review := { retained with wishes := .cannotAscertain .yes, presumed := some (legallyPresumed topic) }
private def onlyUnreasonable : Wishes.Review := { retained with
  exceptions := { safe with unreasonableForThisCarer := .yes }, presumed := some (legallyPresumed topic) }
private def witness : Wishes.Opportunity := {
  review := dangerousWish, person := "Mika", otherwiseTrusted := .yes, closeRelative := .no,
  invite := event "ANHÖRUNG A4" carer "Mika" topic 90, legallyJustifiedDeparture := .no }
private def unrelatedConclusion : Wishes.Opportunity := { witness with
  review := { dangerousWish with presumed := some { legallyPresumed topic with
    assessment := event "ABSCHLUSS E8" carer "Akte" "Sachfremde Angelegenheit" 65 } } }

private def carePractice : Practice := {
  matter, contact := event "KONTAKT K4" carer ctx.person topic 73, contactMeetsNeed := .yes,
  impression := event "EINDRUCK E7" carer "Akte" topic 77, impressionsRegular := .yes,
  discussion := event "BESPRECHUNG B5" carer ctx.person topic 85,
  opportunitiesToRestore := .no, opportunitiesToImprove := .yes,
  contribution := event "BEITRAG L4" carer "Akte" topic 91, contributionUsesRelevantOpportunity := .yes }

private def requestTopic := "Auskunft zu persönlichen Lebensumständen an Jamie · A4"
private def audience := "Jamie"
private def disclosed : Disclosure.Review := {
  will := {
    matter := { matter with question := requestTopic, audience },
    wishes := .declared { earlierWish with
      expressed := event "WUNSCH WA4" ctx.person carer requestTopic 65,
      expresslyRelatesToThisAudience := .yes }, exceptions := safe },
  requester := audience, personalCircumstances := .yes, closeRelative := .yes, trustedPerson := .no,
  request := event "ERSUCHEN EA4" audience carer requestTopic 110, reasonableForCarer := .yes,
  supply := event "AUSKUNFT SA4" carer audience requestTopic 112, supplyHasExactRequestedExtent := .yes }
private def presumedDisclosure : Disclosure.Review := { disclosed with
  will := { disclosed.will with wishes := .cannotAscertain .yes, presumed := some (legallyPresumed requestTopic) } }
private def opposedDisclosure : Disclosure.Review := { disclosed with
  will := { disclosed.will with
    wishes := .declared { earlierWish with
      position := .opposesQuestion, expresslyRelatesToThisAudience := .yes,
      expressed := event "WUNSCH WA4" ctx.person carer requestTopic 65 },
    presumed := some (legallyPresumed requestTopic) } }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem support_and_internal_necessity_have_their_own_consequences :
  yes activeSupport.legalWorkOwed ∧ yes activeSupport.supportOwed ∧ yes activeSupport.supportProvided ∧
  no activeSupport.useInternallyJustified ∧ yes activeSupport.unnecessaryUse ∧
  yes ({ activeSupport with exerciseOfRepresentationNeeded := .yes } : Activity).useInternallyJustified ∧
  openBy ({ activeSupport with exerciseOfRepresentationNeeded := .unknown } : Activity).useInternallyJustified ∧
  openBy ({ activeSupport with exerciseOfRepresentationNeeded := .unknown } : Activity).unnecessaryUse ∧
  no ({ activeSupport with matter := { matter with area := .ordinary "Anderer Bereich" } } : Activity).legalWorkOwed := by decide

theorem retained_wishes_and_danger_require_exact_facts :
  yes retained.selfDirectionOwed ∧ yes retained.wishesNeedInquiry ∧ yes retained.followingOwed ∧ yes retained.earlierWishRetained ∧
  no ({ retained with wishes := .declared { earlierWish with visiblyAbandoned := .yes } } : Wishes.Review).followingOwed ∧
  openBy ({ retained with wishes := .declared { earlierWish with visiblyAbandoned := .unknown } } : Wishes.Review).followingOwed ∧
  no ({ retained with wishes := .declared { earlierWish with
    expressed := event "LATER W1" ctx.person carer topic 79, visiblyAbandoned := .yes } } : Wishes.Review).followingOwed ∧
  yes dangerousWish.dangerException ∧ no dangerousWish.followingOwed ∧
  yes ({ dangerousWish with exceptions := { danger with incapabilityCausedByIllnessOrDisability := .no } } : Wishes.Review).followingOwed ∧
  openBy ({ dangerousWish with exceptions := { danger with incapabilityCausedByIllnessOrDisability := .unknown } } : Wishes.Review).followingOwed := by decide

theorem presumed_will_does_not_follow_from_unreasonableness_alone :
  yes onlyUnreasonable.unreasonablenessException ∧ no onlyUnreasonable.followingOwed ∧
  no onlyUnreasonable.presumedWillInquiryOwed ∧ no onlyUnreasonable.establishedPresumedWill ∧
  yes dangerousWish.presumedWillInquiryOwed ∧ yes dangerousWish.establishedPresumedWill ∧
  yes notAscertainable.presumedWillInquiryOwed ∧ yes notAscertainable.presumedWillSupports ∧
  openBy incompleteWish.presumedWillInquiryOwed ∧
  no ({ notAscertainable with presumed := some { legallyPresumed topic with indicators := [⟨.personalValues, "Fremder Anhaltspunkt", "Anderes Thema", .yes⟩] } } : Wishes.Review).establishedPresumedWill ∧
  openBy ({ dangerousWish with presumed := some { legallyPresumed topic with personalValuesConsidered := .unknown } } : Wishes.Review).establishedPresumedWill := by decide

theorem opportunity_and_actual_contact_have_independent_temporal_requirements :
  yes witness.shouldHear ∧ yes witness.invited ∧
  no ({ witness with invite := event "A9" carer "Mika" topic 104 } : Wishes.Opportunity).invited ∧
  yes unrelatedConclusion.shouldHear ∧ openBy unrelatedConclusion.invited ∧
  openBy ({ witness with review := { dangerousWish with presumed := none } } : Wishes.Opportunity).invited ∧
  openBy ({ witness with invite := event "A9" carer "Mika" topic 102 } : Wishes.Opportunity).invited ∧
  yes carePractice.contactRequired ∧ yes carePractice.requiredContactMaintained ∧
  yes carePractice.regularImpressionObtained ∧ yes carePractice.matterDiscussed ∧
  yes carePractice.promoteAbilityOwed ∧ yes carePractice.contributionMade ∧
  no ({ carePractice with discussion := { carePractice.discussion with subject := "Andere Sache" } } : Practice).matterDiscussed ∧
  no ({ carePractice with contact := event "K7" carer ctx.person topic 47 } : Practice).requiredContactMaintained ∧
  openBy ({ carePractice with contribution := {} } : Practice).contributionMade := by decide

theorem disclosure_tracks_the_requested_information_the_person_and_their_will :
  yes disclosed.owed ∧ yes disclosed.given ∧ yes presumedDisclosure.owed ∧
  no opposedDisclosure.owed ∧
  no ({ disclosed with requester := "Andere Person", request := event "EA7" "Andere Person" carer requestTopic 110 } : Disclosure.Review).owed ∧
  no ({ disclosed with reasonableForCarer := .no } : Disclosure.Review).owed ∧
  no ({ disclosed with request := { disclosed.request with subject := "Andere Information" } } : Disclosure.Review).owed ∧
  openBy ({ disclosed with will := { disclosed.will with wishes := .unknown } } : Disclosure.Review).owed ∧
  openBy ({ disclosed with closeRelative := .unknown } : Disclosure.Review).owed ∧
  no ({ disclosed with supply := event "SA4" carer audience requestTopic 109 } : Disclosure.Review).given := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"BETREUERAMT-" ++ id, description, findings, some ctx.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "SELF-HANDLING-SUPPORTED" "Rechtliche Besorgung und Eigenunterstützung in A81 sind geboten. Unterstützung wurde tatsächlich geleistet."
    activeSupport.findings,
  caseRow "ACTUAL-REPRESENTATION-NECESSARY" "Die Notwendigkeit des konkreten Vertretungsgebrauchs ist fallbezogen bestimmt."
    ({ activeSupport with exerciseOfRepresentationNeeded := .yes } : Activity).findings,
  caseRow "REPRESENTATION-NECESSITY-OPEN" "Die vorhandene Betreuung erlaubt eine rechtliche Prüfung. Die Erforderlichkeit des Gebrauchs der Vertretungsmacht bleibt offen."
    ({ activeSupport with exerciseOfRepresentationNeeded := .unknown } : Activity).findings,
  caseRow "TASK-OUTSIDE-APPOINTED-ROLE" "Die Hilfestellung wird für einen anderen als den gerichtlich angeordneten Bereich geltend gemacht."
    ({ activeSupport with matter := { matter with area := .ordinary "Anderer Bereich" } } : Activity).findings,
  caseRow "EARLIER-WISH-REMAINS-APPLICABLE" "Der vor der Bestellung geäußerte Wunsch wird aufrechterhalten; die beiden gesetzlichen Ausnahmen sind ausgeschlossen."
    retained.findings,
  caseRow "EARLIER-WISH-WITHDRAWN" "Ein historischer Wunsch ist ausdrücklich aufgegeben worden. Ob ein anderer Wunsch feststellbar ist, bleibt offen."
    ({ retained with wishes := .declared { earlierWish with visiblyAbandoned := .yes } } : Wishes.Review).findings,
  caseRow "AS-YET-UNKNOWN-WISH-MUST-BE-INVESTIGATED" "Zu A81 ist über mögliche Wünsche noch nichts erhoben."
    ({ retained with wishes := .unknown } : Wishes.Review).findings,
  caseRow "RISK-AND-INABILITY-TO-ACT-ON-RECOGNITION" "Erhebliche Gefahr und die krankheits- oder behinderungsbedingt fehlende Möglichkeit, nach der Einsicht zu handeln, sind belegt."
    dangerousWish.findings,
  caseRow "SERIOUS-RISK-WITHOUT-STATUTORY-CAUSE" "Erhebliche Gefahr allein genügt im Fall nicht für den Ausnahmetatbestand. Der ursächliche Zusammenhang der einschlägigen Unfähigkeit ist ausgeschlossen."
    ({ dangerousWish with exceptions := { danger with incapabilityCausedByIllnessOrDisability := .no } } : Wishes.Review).findings,
  caseRow "SERIOUS-RISK-CAUSATION-OPEN" "Die Gefahrenlage ist belegt. Ob die einschlägige Unfähigkeit auf Krankheit oder Behinderung beruht, bleibt offen."
    ({ dangerousWish with exceptions := { danger with incapabilityCausedByIllnessOrDisability := .unknown } } : Wishes.Review).findings,
  caseRow "UNREASONABLENESS-ALONE" "Die Umsetzung des feststellbaren Wunsches ist unzumutbar. Die Voraussetzungen der Gefahrenausnahme sind ausgeschlossen."
    onlyUnreasonable.findings,
  caseRow "NO-WISH-ASCERTAINABLE-AFTER-INQUIRY" "Angemessene Ermittlungen ergeben keinen feststellbaren Wunsch. Der mutmaßliche Wille ist anhand konkret bezeichneter Anhaltspunkte eingeordnet."
    notAscertainable.findings,
  caseRow "INCOMPLETE-WISH-INQUIRY" "Die erforderliche Aufklärung über den Wunsch wurde bislang nicht abgeschlossen."
    incompleteWish.findings,
  caseRow "FOREIGN-INDICIUM-DOES-NOT-SUBSTANTIATE-PRESUMED-WILL" "Der vorgelegte Anhaltspunkt bezieht sich auf ein anderes Thema."
    ({ notAscertainable with presumed := some { legallyPresumed topic with
      indicators := [⟨.personalValues, "Fremder Anhaltspunkt", "Anderes Thema", .yes⟩] } } : Wishes.Review).findings,
  caseRow "TRUSTED-PERSON-INVITED" "Die konkret bezeichnete Vertrauensperson konnte sich vor dem Abschluss der Willensermittlung äußern."
    witness.findings,
  caseRow "TRUSTED-PERSON-OPPORTUNITY-OPEN" "Die konkrete Vertrauensperson soll Gelegenheit zur Äußerung erhalten. Ob das bereits geschehen ist, ist ungeklärt."
    ({ witness with invite := {} } : Wishes.Opportunity).findings,
  caseRow "WRONG-INQUIRY-CONCLUSION-CANNOT-DETERMINE-HEARING-TIME"
    "Die Äußerungsgelegenheit ist belegt. Der angegebene frühere Abschluss gehört zu einer anderen Willensermittlung. Ihre Rechtzeitigkeit bleibt offen."
    unrelatedConclusion.findings,
  caseRow "CONTACT-IMPRESSION-DISCUSSION-AND-CONTRIBUTION" "Vier belegt zugeordnete Schritte der Betreuung, einschließlich einer konkret verfügbaren Möglichkeit zur Verbesserung der Selbstbesorgung."
    carePractice.findings,
  caseRow "DISCUSSION-BELONGS-TO-ANOTHER-TOPIC" "Die Akte belegt ein Gespräch, das sich auf eine andere Angelegenheit bezog."
    ({ carePractice with discussion := { carePractice.discussion with subject := "Andere Sache" } } : Practice).findings,
  caseRow "CONTRIBUTION-OPEN" "Eine Möglichkeit zur Verbesserung ist bekannt. Ob ein rechtlich beachtlicher Beitrag geleistet wurde, bleibt offen."
    ({ carePractice with contribution := {} } : Practice).findings,
  caseRow "QUALIFYING-DISCLOSURE-WITH-CURRENT-WISH" "Ein nahestehender Angehöriger verlangt die konkret bezeichnete Auskunft. Der auf ihn und diese Auskunft bezogene Wunsch und die Zumutbarkeit stehen fest."
    disclosed.findings,
  caseRow "DISCLOSURE-COMPATIBLE-WITH-PRESUMED-WILL" "Ein unmittelbarer Wunsch ist nach Ermittlungen nicht feststellbar. Der mutmaßliche Wille befürwortet diese Auskunft an die bezeichnete Person."
    presumedDisclosure.findings,
  caseRow "DISCLOSURE-OPPOSED-BY-CONTROLLING-WISH" "Ein feststellbarer und zu beachtender Wunsch richtet sich gegen genau diese Auskunft."
    opposedDisclosure.findings,
  caseRow "DISCLOSURE-OTHER-REQUESTER" "Eine andere Person verlangt dieselbe Information. Der bisherige Willensbefund ist allein für Jamie bestimmt."
    ({ disclosed with requester := "Andere Person", request := event "EA7" "Andere Person" carer requestTopic 110 } : Disclosure.Review).findings,
  caseRow "DISCLOSURE-UNREASONABLE" "Der Wille ist für die Auskunft belegt. Die Zumutbarkeit der Auskunftserteilung ist verneint."
    ({ disclosed with reasonableForCarer := .no } : Disclosure.Review).findings,
  caseRow "DISCLOSURE-WILL-OPEN" "Die Voraussetzungen eines Ersuchens liegen vor. Feststellbarer Wunsch oder mutmaßlicher Wille wurden noch nicht eingeordnet."
    ({ disclosed with will := { disclosed.will with wishes := .unknown } } : Disclosure.Review).findings]

end Examples

def package : Package := ⟨"adult-care-duties-and-wishes", "Betreuerpflichten, Wünsche und Auskunft nach §§ 1821–1822 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareDutiesAndWishes
