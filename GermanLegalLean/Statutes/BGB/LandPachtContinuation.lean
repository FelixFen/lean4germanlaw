import GermanLegalLean.Statutes.BGB.LandPachtSpecialNotice

namespace GermanLegalLean.BGB.LandPachtContinuation

open AvoidanceGrounds (Moment Observation)
open PachtContracts (branch fact gap relate sameMoment)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct before)
open LandPachtTerms (Declaration PachtNotice FixedTerm LeadTime)
open LandPachtSpecialNotice (afterEvent)

abbrev hardshipSource := "bgb.595.1.1.hardship-unjustified-after-weighing-lessor-interests"
abbrev enterpriseSource := "bgb.595.1.1.1.enterprise-is-economic-existence"
abbrev parcelSource := "bgb.595.1.1.2.parcel-needed-for-livelihood-enterprise"
abbrev repeatedSource := "bgb.595.1.2.repeated-continuation-demands"
abbrev durationSource := "bgb.595.2.1.duration-reasonable-in-all-circumstances"
abbrev termsSource := "bgb.595.2.2.reasonable-adjustment-if-old-terms-unreasonable"
abbrev exclusionsSource := "bgb.595.3.1.statutorily-excluded-continuation"
abbrev tenantEndedSource := "bgb.595.3.1.1.tenant-gave-notice"
abbrev lessorGroundSource := "bgb.595.3.1.2.lessor-has-specific-extraordinary-ground"
abbrev longTermSource := "bgb.595.3.1.3.eighteen-or-twelve-year-agreed-term"
abbrev temporarySource := "bgb.595.3.1.4.temporary-pacht-repossession-or-public-task"
abbrev demandFormSource := "bgb.595.4.1.continuation-demand-in-text-form"
abbrev explanationsSource := "bgb.595.4.2.prompt-explanation-on-lessor-demand"
abbrev mayRefuseSource := "bgb.595.5.1.lessor-may-refuse-late-demand-or-after-refusal"
abbrev shortDemandSource := "bgb.595.5.2.one-month-after-notice-if-short-notice-period"
abbrev courtSource := "bgb.595.6.1.court-decides-on-continuation-duration-and-terms"
abbrev maximumSource := "bgb.595.6.2.court-limited-by-twelve-or-eighteen-years-from-current-start"
abbrev partialSource := "bgb.595.6.3.continuation-can-be-limited-to-part"
abbrev fileSource := "bgb.595.7.1.nine-months-before-end-or-two-months-after-notice"
abbrev lateFileSource := "bgb.595.7.2.court-may-admit-to-avoid-undue-hardship-before-expiry"
abbrev waiverSource := "bgb.595.8.1.waiver-only-to-settle-a-dispute-in-court-or-professional-conciliation"
abbrev benefitSource := "bgb.595.8.2.invalid-special-benefit-or-disadvantage-for-use-or-nonuse"

inductive PachtCategory where
  | business | parcelsEstablishBusiness | reclaimedMoorOrWaste | otherParcel
  deriving BEq, Repr

def PachtCategory.yearLimit : PachtCategory → Nat
  | .otherParcel => 12
  | _ => 18

inductive DurationFile where
  | fixed (term : FixedTerm)
  | indefinite (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure ContinuationClaim where
  link : LandMatter
  category : PachtCategory
  categoryLegallyEstablished : Evidence := .unknown
  ending : Moment
  endingLegallyEstablishedWithoutTheContinuation : Evidence := .unknown
  businessFormsEconomicLivelihood : Evidence := .unknown
  parcelNeededToMaintainBusiness : Evidence := .unknown
  unexcusedHardshipAfterBalancing : Evidence := .unknown
  yearsOfAgreedTerm : DurationFile := .unknown
  tenantGaveEffectiveNotice : Evidence := .unknown
  lessorMayTerminateImmediately : Evidence := .unknown
  lessorMayTerminateUnder593a : Evidence := .unknown
  lessorGaveDeathNoticeUnder594d : Evidence := .unknown
  onlyTemporaryPacht : Evidence := .unknown
  lessorPlansOwnUse : Evidence := .unknown
  lessorPlansStatutoryOrOtherPublicTask : Evidence := .unknown
  demand : Declaration
  deriving Repr

def ContinuationClaim.baseline (c : ContinuationClaim) (src : String) : Guard := .all [
  c.link.scope src,
  fact src "Bezeichnete Beendigung ohne die gerade verlangte Fortsetzung ist rechtlich bestimmt"
    c.endingLegallyEstablishedWithoutTheContinuation,
  relate c.link.lease.conclusion (.occurred c.ending) Moment.noLaterThan src "Bezeichnetes Pachtende liegt seit Vertragsschluss"]

def ContinuationClaim.categoryConfirmed (c : ContinuationClaim) (src : String) : Guard :=
  fact src "Rechtskategorie dieses Betriebs oder Grundstücks ist einschließlich der Einordnung nach Absatz 3 Nummer 3 bestimmt"
    c.categoryLegallyEstablished

def ContinuationClaim.livelihood (c : ContinuationClaim) : Guard :=
  let src := if c.category == .business then enterpriseSource else parcelSource
  .all [c.categoryConfirmed src,
    fact src "Der landwirtschaftliche Betrieb bildet die wirtschaftliche Lebensgrundlage des Pächters"
      c.businessFormsEconomicLivelihood,
    if c.category == .business then .top
    else fact src "Der Pächter benötigt gerade das gepachtete Grundstück zur Erhaltung dieses Betriebs"
      c.parcelNeededToMaintainBusiness]

def ContinuationClaim.hardship (c : ContinuationClaim) : Guard := .all [
  c.baseline hardshipSource,c.livelihood,
  fact hardshipSource "Vertragsgemäße Beendigung wäre für Pächter oder Familie eine selbst bei Würdigung berechtigter Verpächterinteressen nicht zu rechtfertigende Härte"
    c.unexcusedHardshipAfterBalancing]

def ContinuationClaim.tenantNotice (c : ContinuationClaim) : Guard :=
  fact tenantEndedSource "Pächter hat dieses Pachtverhältnis rechtlich wirksam gekündigt" c.tenantGaveEffectiveNotice

def ContinuationClaim.lessorGround (c : ContinuationClaim) : Guard := .any [
  fact lessorGroundSource "Verpächter ist in diesem Fall zur außerordentlichen fristlosen Kündigung berechtigt" c.lessorMayTerminateImmediately,
  fact lessorGroundSource "Verpächter ist gerade nach § 593a zur außerordentlichen Kündigung mit gesetzlicher Frist berechtigt"
    c.lessorMayTerminateUnder593a]

def ContinuationClaim.longTerm (c : ContinuationClaim) : Guard := .all [c.categoryConfirmed longTermSource,
  match c.yearsOfAgreedTerm with
  | .fixed t => t.atLeastYears c.link c.category.yearLimit false longTermSource
  | .indefinite .yes => fact longTermSource "Eine ausschließende bestimmte Laufzeit ist vereinbart" .no
  | .indefinite .disputed => fact longTermSource "Unbestimmte Laufzeit ist streitig" .disputed
  | .indefinite _ => gap longTermSource "Rechtlich unbestimmte Laufzeit ist noch nicht festgestellt"
  | .unknown => gap longTermSource "Rechtlich vereinbarte Laufzeit oder festgestellte unbestimmte Dauer"
  | .disputed => fact longTermSource "Rechtlich vereinbarte Laufzeit ist streitig" .disputed]

def ContinuationClaim.temporaryUse (c : ContinuationClaim) : Guard := .all [
  fact temporarySource "Pachtsache ist nur vorübergehend verpachtet" c.onlyTemporaryPacht,
  .any [fact temporarySource "Verpächter will genau diese Sache in eigene Nutzung nehmen" c.lessorPlansOwnUse,
        fact temporarySource "Verpächter will die Sache zur Erfüllung gesetzlicher oder sonstiger öffentlicher Aufgaben verwenden"
          c.lessorPlansStatutoryOrOtherPublicTask]]

def ContinuationClaim.statutoryExclusions (c : ContinuationClaim) : Guard :=
  .any [c.tenantNotice,c.lessorGround,c.longTerm,c.temporaryUse]

def ContinuationClaim.mayClaim (c : ContinuationClaim) : Guard := .all [
  c.hardship,.deny c.statutoryExclusions,
  .deny (fact LandPachtSpecialNotice.regularContinuationExcludedSource
    "Verpächter hat wirksam nach dem Tod des Pächters gemäß § 594d Absatz 1 gekündigt" c.lessorGaveDeathNoticeUnder594d)]

def ContinuationClaim.requestedInTextForm (c : ContinuationClaim) : Guard :=
  let p := c.link.lease.ref
  .all [c.baseline demandFormSource,
    c.demand.received c.link p.tenant p.landlord demandFormSource "Erklärung des Fortsetzungsverlangens vom Pächter an den Verpächter",
    c.demand.formMet demandFormSource "Textform"]

structure ReasonsReview where
  asked : Declaration
  reply : Declaration
  suppliedWithoutUndueDelay : Evidence := .unknown
  deriving Repr

def ReasonsReview.owed (r : ReasonsReview) (c : ContinuationClaim) : Guard :=
  let p := c.link.lease.ref
  .all [c.requestedInTextForm,
    r.asked.received c.link p.landlord p.tenant explanationsSource "Verpächter verlangt Auskunft zu diesem Fortsetzungsverlangen",
    relate c.demand.act.event r.asked.act.event Moment.noLaterThan explanationsSource "Auskunftsverlangen folgt auf das Fortsetzungsverlangen"]

def ReasonsReview.explained (r : ReasonsReview) (c : ContinuationClaim) : Guard :=
  let p := c.link.lease.ref
  .all [r.owed c,
    r.reply.received c.link p.tenant p.landlord explanationsSource "Auskunft über Gründe gerade dieses Fortsetzungsverlangens",
    relate r.asked.act.event r.reply.act.event Moment.noLaterThan explanationsSource "Der Pächter beantwortet das zugegangene Auskunftsverlangen",
    fact explanationsSource "Die Auskunft wurde nach Fallbeurteilung unverzüglich erteilt" r.suppliedWithoutUndueDelay]

inductive TimingBasis where
  | ordinary (demand filing : LeadTime) (confirmedNotTheShortNoticeCase : Evidence)
  | shortNotice (notice : PachtNotice) (agreedNoticePeriodMonths : Nat) (qualifyingAgreement : Evidence)
      (place : Option String) (holidays : Deadlines.Holidays)
  | unknown | disputed
  deriving Repr

def TimingBasis.timely (b : TimingBasis) (c : ContinuationClaim) (declared : Observation) (filing : Bool) : Guard :=
  let src := if filing then fileSource else mayRefuseSource
  match b with
  | .ordinary demand application confirmed => .all [
      fact src "Es gilt die allgemeine Vorlauffrist vor dem rechtlichen Pachtende" confirmed,
      (if filing then application else demand).met c.link c.ending declared src
        (if filing then "Letzter Tag mindestens neun Monate vor Ende" else "Letzter Tag mindestens ein Jahr vor Ende")]
  | .shortNotice n months valid place holidays =>
    if n.link.matter != c.link.matter || !sameMoment n.effectiveEnd c.ending ||
        !sameMoment n.link.lease.asOf c.link.lease.asOf then
      gap src "Für diese Sonderfrist ist die zum selben Pachtende wirksame Kündigung erforderlich"
    else .all [n.partyWriting,
      fact shortDemandSource "Die Pachtparteien haben die rechtlich einschlägige Kündigungsfrist wirksam vereinbart" valid,
      .check "Vereinbarte Kündigungsfrist beträgt höchstens zwölf Monate" (months ≤ 12),
      relate n.notice.act.event declared Moment.noLaterThan src "Erklärung geht seit Zugang dieser Kündigung zu",
      match n.notice.act.event.when?,declared.when? with
      | some received,some delivered =>
        match afterEvent received (.months (if filing then 2 else 1)) (.declaration place) holidays with
        | some cutoff => .check "Ein- oder Zweimonatsfrist seit Zugang der Kündigung gewahrt" (!cutoff.noLaterThan delivered)
        | none => gap src "Ein- oder Zweimonatsfrist nach Zugang und maßgeblichem örtlichem Kalender"
      | _,_ => gap src "Zeitpunkte des Kündigungszugangs und der anschließenden Erklärung"]
  | .unknown => gap src "Rechtlich einschlägiger Vorlauf oder kürzere vereinbarte Kündigungsfrist"
  | .disputed => fact src "Maßgeblicher Fristenweg ist streitig" .disputed

def ContinuationClaim.lessorMayRefuse (c : ContinuationClaim) (b : TimingBasis) (refusedEarlier594Inquiry : Evidence) : Guard :=
  .all [c.baseline mayRefuseSource,
    .any [.deny (b.timely c c.demand.act.event false),
      fact mayRefuseSource "Derselbe Pächter hat Fortsetzung auf eine rechtlich einschlägige Anfrage des Verpächters nach § 594 abgelehnt"
        refusedEarlier594Inquiry]]

inductive TermsPlan where
  | same | adjusted (reasonableAdjustment : Evidence) | unknown | disputed
  deriving Repr

structure ProposedContinuation where
  key : MatterRef
  untilAt : Moment
  durationReasonableAllCircumstances : Evidence := .unknown
  continuingOnOldTermsReasonableToLessor : Evidence := .unknown
  conditions : TermsPlan
  part : Option String := none
  partLegallyApprovable : Evidence := .unknown
  deriving Repr

def ProposedContinuation.endReasonable (p : ProposedContinuation) (c : ContinuationClaim) : Guard :=
  if p.key != c.link.matter then gap durationSource "Verlängerungsdauer betrifft genau diesen Pachtgegenstand"
  else .all [before (.occurred c.ending) (.occurred p.untilAt) durationSource "Fortsetzungszeit erstreckt sich über das ursprüngliche Pachtende hinaus",
    fact durationSource "Genau diese Fortsetzungsdauer ist unter Berücksichtigung aller Umstände angemessen"
      p.durationReasonableAllCircumstances]

def ProposedContinuation.termsReasonable (p : ProposedContinuation) : Guard :=
  let old := fact termsSource "Fortsetzung nach bisherigen Bedingungen ist dem Verpächter zuzumuten"
    p.continuingOnOldTermsReasonableToLessor
  match p.conditions with
  | .same => old
  | .adjusted changed => .all [.deny old,fact termsSource "Verlangte Änderung der Bedingungen ist angemessen" changed]
  | .unknown => gap termsSource "Fortsetzung zu bisherigen oder angemessen geänderten Bedingungen"
  | .disputed => fact termsSource "Zumutbare Fortsetzungsbedingungen sind streitig" .disputed

def ProposedContinuation.withinLimit (p : ProposedContinuation) (c : ContinuationClaim) : Guard := .all [
  c.categoryConfirmed maximumSource,
  c.link.lease.interval.begins.seen c.link.lease.asOf "Beginn des laufenden Pachtverhältnisses" [maximumSource],
  fact maximumSource "Beginn des laufenden Pachtverhältnisses ist rechtlich maßgeblich"
    c.link.lease.interval.effectiveIntervalEstablished,
  match c.link.lease.interval.begins.when? with
  | some start =>
    match LandPachtTerms.dayPeriodEnd start.day (.years c.category.yearLimit) with
    | some last => .check s!"Das beantragte Ende überschreitet die gesetzliche Grenze ab Beginn des laufenden Pachtverhältnisses nicht"
        (p.untilAt.noLaterThan ⟨last,start.second⟩)
    | none => gap maximumSource "Kalendarische Grenze der gerichtlichen Fortsetzung"
  | none => gap maximumSource "Zeitpunkt des rechtlichen Beginns der laufenden Pacht"]

def ProposedContinuation.partAllowed (p : ProposedContinuation) : Guard :=
  match p.part with
  | none => .top
  | some named => .all [.check "Teil der Pachtsache ist konkret bezeichnet" !named.isEmpty,
      fact partialSource "Fortsetzung lässt sich rechtlich auf diesen Teil der Pachtsache beschränken" p.partLegallyApprovable]

structure CourtReview where
  application : Declaration
  court : String
  noAgreement : Evidence := .unknown
  lessorRefusesBasedOnParagraphFive : Evidence := .unknown
  lateAdmission : Observation := .unknown
  lateAdmissionBySameCourtForThisApplication : Evidence := .unknown
  neededToAvoidUndueHardship : Evidence := .unknown
  deriving Repr

def CourtReview.filed (j : CourtReview) (c : ContinuationClaim) : Guard := .all [
  .check "Zuständiges Landwirtschaftsgericht ist bezeichnet" !j.court.isEmpty,
  j.application.received c.link c.link.lease.ref.tenant j.court fileSource "Antrag des Pächters bei diesem Landwirtschaftsgericht",
  relate c.demand.act.event j.application.act.event Moment.noLaterThan fileSource "Antrag betrifft das bereits erhobene Fortsetzungsverlangen"]

def CourtReview.lateAdmissionAvailable (j : CourtReview) (c : ContinuationClaim) (b : TimingBasis) : Guard := .all [
  j.filed c,.deny (b.timely c j.application.act.event true),
  before j.application.act.event (.occurred c.ending) lateFileSource "Gerichtlicher Antrag wird noch vor Ablauf des Pachtvertrags gestellt",
  fact lateFileSource "Zulassung des verspäteten Antrags ist zur Vermeidung einer unbilligen Härte geboten"
    j.neededToAvoidUndueHardship]

def CourtReview.lateAdmitted (j : CourtReview) (c : ContinuationClaim) (b : TimingBasis) : Guard := .all [
  j.lateAdmissionAvailable c b,j.lateAdmission.seen c.link.lease.asOf "Das Gericht hat den verspäteten Antrag zugelassen" [lateFileSource],
  relate j.application.act.event j.lateAdmission Moment.noLaterThan lateFileSource "Zulassung folgt auf die Antragstellung",
  before j.lateAdmission (.occurred c.ending) lateFileSource "Bei nachträglicher Zulassung ist der Pachtvertrag noch nicht abgelaufen",
  fact lateFileSource "Zulassung dieses Antrags durch dasselbe Landwirtschaftsgericht ist zugeordnet"
    j.lateAdmissionBySameCourtForThisApplication]

def CourtReview.mayDecide (j : CourtReview) (c : ContinuationClaim) (b : TimingBasis) : Guard := .all [
  c.requestedInTextForm,j.filed c,
  fact courtSource "Zwischen Pächter und Verpächter ist zu dieser Fortsetzung keine Einigung zustande gekommen" j.noAgreement,
  .any [b.timely c j.application.act.event true,j.lateAdmitted c b]]

def CourtReview.mayOrder (j : CourtReview) (c : ContinuationClaim) (b : TimingBasis) (p : ProposedContinuation)
    (refusedEarlier594Inquiry : Evidence) : Guard := .all [
  j.mayDecide c b,c.mayClaim,
  .deny (.all [c.lessorMayRefuse b refusedEarlier594Inquiry,
    fact mayRefuseSource "Verpächter hat die Fortsetzung gerade aus dem rechtlich bestehenden Grund nach Absatz 5 abgelehnt"
      j.lessorRefusesBasedOnParagraphFive]),
  p.endReasonable c,p.termsReasonable,p.withinLimit c,p.partAllowed]

inductive WaiverForum where
  | court | professionalPachtConciliation | elsewhere | unknown | disputed
  deriving Repr

inductive ClauseKind where
  | waiver (forum : WaiverForum) (settlesPachtDispute : Evidence)
  | specialBenefitForExercise | specialBenefitForNonexercise
  | specialDisadvantageForExercise | specialDisadvantageForNonexercise
  | other | unknown | disputed
  deriving Repr

structure ClauseReview where
  link : LandMatter
  agreed : Observation
  affectsRightsInSections595OneToSeven : Evidence := .unknown
  clause : ClauseKind
  deriving Repr

def ClauseReview.applies (c : ClauseReview) (src : String) : Guard := .all [
  c.link.scope src,c.agreed.seen c.link.lease.asOf "Betroffene Vereinbarung ist geschlossen" [src],
  fact src "Vereinbarung betrifft Rechte nach § 595 Absätze 1 bis 7" c.affectsRightsInSections595OneToSeven]

def ClauseReview.waiverAllowed (c : ClauseReview) : Guard := .all [c.applies waiverSource,
  match c.clause with
  | .waiver .court settlement | .waiver .professionalPachtConciliation settlement =>
      fact waiverSource "Verzicht wird zur Beilegung dieses Pachtstreits vor der zugelassenen Stelle erklärt" settlement
  | .waiver .unknown _ | .unknown => gap waiverSource "Verzichtserklärung und die hierfür gewählte Stelle"
  | .waiver .disputed _ | .disputed => fact waiverSource "Gewählte Stelle oder Verzicht ist streitig" .disputed
  | _ => .bottom]

def ClauseReview.inducementInvalid (c : ClauseReview) : Guard := .all [c.applies benefitSource,
  match c.clause with
  | .specialBenefitForExercise | .specialBenefitForNonexercise |
    .specialDisadvantageForExercise | .specialDisadvantageForNonexercise => .top
  | .unknown => gap benefitSource "Besonderer Vorteil oder Nachteil wegen Ausübung oder Nichtausübung"
  | .disputed => fact benefitSource "Besonderer Vorteil oder Nachteil oder sein Bezug zur Rechtsausübung ist streitig" .disputed
  | _ => .bottom]

def claimFindings (c : ContinuationClaim) (b : TimingBasis) (p : ProposedContinuation) (j : CourtReview)
    (refusedEarlier : Evidence) (repeated : Bool) : List (Branch String) :=
  let emit := fun id label src g => branch "land-pacht-continuation" id label c.link.lease src g
  let livelihoodSource := if c.category == .business then enterpriseSource else parcelSource
  [emit "hardship" "Die Voraussetzungen der wirtschaftlichen Lebensgrundlage und der unzumutbaren Härte sind erfüllt."
      [hardshipSource,livelihoodSource] c.hardship,
   emit "no-continuation-tenant-notice" "Die eigene Kündigung des Pächters schließt die Fortsetzung aus."
      [exclusionsSource,tenantEndedSource] (.all [c.baseline tenantEndedSource,c.tenantNotice]),
   emit "no-continuation-lessor-ground" "Das gesetzlich bezeichnete außerordentliche Kündigungsrecht des Verpächters schließt die Fortsetzung aus."
      [exclusionsSource,lessorGroundSource] (.all [c.baseline lessorGroundSource,c.lessorGround]),
   emit "no-continuation-long-term" "Die vereinbarte Vertragsdauer erreicht die einschlägige Ausschlussgrenze."
      [exclusionsSource,longTermSource] (.all [c.baseline longTermSource,c.longTerm]),
   emit "no-continuation-temporary" "Vorübergehende Verpachtung und beabsichtigte Eigen- oder öffentliche Nutzung schließen die Fortsetzung aus."
      [exclusionsSource,temporarySource] (.all [c.baseline temporarySource,c.temporaryUse]),
   emit "continuation-right" (if repeated then "Der Pächter kann Fortsetzung erneut verlangen." else "Der Pächter kann Fortsetzung verlangen.")
      (if repeated then [hardshipSource,livelihoodSource,repeatedSource] else [hardshipSource,livelihoodSource]) c.mayClaim,
   emit "demand-text-form" "Das Fortsetzungsverlangen ist dem Verpächter in Textform zugegangen."
      [demandFormSource] c.requestedInTextForm,
   emit "reasonable-duration" "Die verlangte Dauer ist nach den geprüften Umständen angemessen."
      [durationSource] (.all [c.mayClaim,p.endReasonable c]),
   emit "terms-of-continuation" "Die verlangten Fortsetzungsbedingungen erfüllen den gesetzlichen Maßstab."
      [termsSource] (.all [c.mayClaim,p.termsReasonable]),
   emit "lessor-may-refuse" "Der Verpächter kann die Fortsetzung wegen fehlender Rechtzeitigkeit oder früherer Ablehnung verweigern."
      [mayRefuseSource] (c.lessorMayRefuse b refusedEarlier),
   emit "request-timely" "Das konkrete Verlangen wahrt die jeweils einschlägige Zugangsfrist."
      (match b with | .shortNotice .. => [mayRefuseSource,shortDemandSource] | _ => [mayRefuseSource])
      (.all [c.requestedInTextForm,b.timely c c.demand.act.event false]),
   emit "court-application-timely" "Der Antrag des Pächters ist innerhalb der jeweils einschlägigen Frist eingegangen."
      [fileSource] (.all [j.filed c,b.timely c j.application.act.event true]),
   emit "late-application-admissible" "Das Gericht kann den verspäteten Antrag zur Vermeidung unbilliger Härte zulassen."
      [lateFileSource] (j.lateAdmissionAvailable c b),
   emit "court-may-decide" "Das Landwirtschaftsgericht kann auf Antrag über Fortsetzung, Dauer und Bedingungen entscheiden."
      [courtSource] (j.mayDecide c b),
   emit "court-may-order" "Die gerichtliche Fortsetzung im geprüften Umfang wahrt die gesetzliche Höchstdauer."
      (if p.part.isSome then [maximumSource,partialSource] else [maximumSource]) (j.mayOrder c b p refusedEarlier)]

def reasonFindings (r : ReasonsReview) (c : ContinuationClaim) : List (Branch String) :=
  [branch "land-pacht-continuation" "reasons-expected" "Auf Verlangen des Verpächters soll der Pächter unverzüglich über die Gründe Auskunft geben."
    c.link.lease [explanationsSource] (r.owed c),
   branch "land-pacht-continuation" "reasons-communicated" "Die Auskunft zu diesem Fortsetzungsverlangen ist unverzüglich erfolgt."
    c.link.lease [explanationsSource] (r.explained c)]

def clauseFindings (c : ClauseReview) : List (Branch String) :=
  [branch "land-pacht-continuation" "waiver-allowed" "Der Verzicht zur Beilegung des Pachtstreits wurde vor einer gesetzlich zugelassenen Stelle erklärt."
    c.link.lease [waiverSource] c.waiverAllowed,
   branch "land-pacht-continuation" "inducement-invalid" "Vereinbarter besonderer Vor- oder Nachteil für Ausübung oder Nichtausübung ist unwirksam."
    c.link.lease [benefitSource] c.inducementInvalid]

namespace Examples

open PachtContracts.Examples (review parcel)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def r := {review with asOf := civil 2027 6 6,conclusion := .occurred (civil 2017 12 1),interval :=
  {review.interval with begins := .occurred (civil 2018 1 1),statusThrough := civil 2028 1 1}}
private def m := link "Fortsetzung der Landpacht" r
private def endAt := civil 2028 1 1
private def d (id actor target : String) (t : Moment) : Declaration := ⟨id,⟨m.matter,actor,target,.occurred t,.yes⟩,.yes⟩
private def claim : ContinuationClaim := {
  link := m,category := .otherParcel,categoryLegallyEstablished := .yes,ending := endAt,
  endingLegallyEstablishedWithoutTheContinuation := .yes,businessFormsEconomicLivelihood := .yes,
  parcelNeededToMaintainBusiness := .yes,unexcusedHardshipAfterBalancing := .yes,
  yearsOfAgreedTerm := .fixed ⟨m.matter,civil 2018 1 1,endAt,.yes⟩,tenantGaveEffectiveNotice := .no,
  lessorMayTerminateImmediately := .no,lessorMayTerminateUnder593a := .no,lessorGaveDeathNoticeUnder594d := .no,
  onlyTemporaryPacht := .no,lessorPlansOwnUse := .no,lessorPlansStatutoryOrOtherPublicTask := .no,
  demand := d "VERLANGEN-1" parcel.tenant parcel.landlord (civil 2026 12 31)}
private def business := {claim with category := .business,parcelNeededToMaintainBusiness := .no}
private def plan : ProposedContinuation := ⟨m.matter,civil 2030 1 1,.yes,.yes,.same,some "Südacker",.yes⟩
private def bound (day : Deadlines.Date) : LeadTime := ⟨m.matter,endAt,day,.yes⟩
private def timing : TimingBasis := .ordinary (bound (civil 2026 12 31).day) (bound (civil 2027 3 31).day) .yes
private def court := "Landwirtschaftsgericht Süd"
private def j : CourtReview := { application := d "ANTRAG-1" parcel.tenant court (civil 2027 3 31),court,noAgreement := .yes,lessorRefusesBasedOnParagraphFive := .no }
private def late : CourtReview := { j with
  application := d "ANTRAG-2" parcel.tenant court (civil 2027 4 1)
  lateAdmission := .occurred (civil 2027 4 5)
  lateAdmissionBySameCourtForThisApplication := .yes
  neededToAvoidUndueHardship := .yes }
private def clause : ClauseReview := ⟨m,.occurred (civil 2027 1 4),.yes,.waiver .court .yes⟩
private def request := d "ERKLAERUNG-GRUENDE" parcel.landlord parcel.tenant (civil 2027 1 3)
private def reply := d "AUSKUNFT" parcel.tenant parcel.landlord (civil 2027 1 5)
private def reasons : ReasonsReview := ⟨request,reply,.yes⟩
private def earlyNotice : PachtNotice := ⟨m,d "KUENDIGUNG" parcel.landlord parcel.tenant (civil 2027 1 4),endAt⟩
private def short : TimingBasis := .shortNotice earlyNotice 12 .yes (some "Potsdam")
  [⟨(civil 2027 2 4).day,"Potsdam",.no⟩,⟨(civil 2027 3 4).day,"Potsdam",.no⟩]
private def cShort : ContinuationClaim := {claim with demand := d "VERLANGEN-2" parcel.tenant parcel.landlord (civil 2027 2 4)}
private def jShort : CourtReview := {j with application := d "ANTRAG-3" parcel.tenant court (civil 2027 3 4)}
private def atTwelve : ContinuationClaim := {claim with yearsOfAgreedTerm := .fixed ⟨m.matter,civil 2018 1 1,civil 2030 1 1,.yes⟩}
private def atEighteen : ContinuationClaim := {business with yearsOfAgreedTerm := .fixed ⟨m.matter,civil 2018 1 1,civil 2036 1 1,.yes⟩}

set_option maxHeartbeats 14500000
set_option maxRecDepth 8192

theorem landNeedAndHardshipAreEvaluatedForTheProperPachtCategory :
    claim.mayClaim.established = true ∧ business.mayClaim.established = true ∧
    {claim with parcelNeededToMaintainBusiness := .no}.mayClaim.established false = true ∧
    {claim with unexcusedHardshipAfterBalancing := .no}.mayClaim.established false = true ∧
    {claim with lessorGaveDeathNoticeUnder594d := .yes}.mayClaim.established false = true ∧
    openBy {claim with unexcusedHardshipAfterBalancing := .unknown}.mayClaim = true := by decide

theorem eachExclusionHasAnIndependentTriggerAndUsesItsAgreedTermThreshold :
    {claim with tenantGaveEffectiveNotice := .yes}.statutoryExclusions.established = true ∧
    {claim with lessorMayTerminateImmediately := .yes}.statutoryExclusions.established = true ∧
    {claim with lessorMayTerminateUnder593a := .yes}.statutoryExclusions.established = true ∧
    atTwelve.statutoryExclusions.established = true ∧
    {atTwelve with category := .business}.statutoryExclusions.established false = true ∧
    atEighteen.statutoryExclusions.established = true ∧
    {claim with onlyTemporaryPacht := .yes,lessorPlansOwnUse := .yes}.statutoryExclusions.established = true ∧
    {claim with lessorPlansStatutoryOrOtherPublicTask := .yes}.statutoryExclusions.established false = true := by decide

theorem termLimitsConditionsAndPartialContinuationAreSeparatelyEvaluated :
    (j.mayOrder claim timing plan .no).established = true ∧
    (j.mayOrder claim timing {plan with untilAt := civil 2030 1 2} .no).established false = true ∧
    (j.mayOrder claim timing {plan with partLegallyApprovable := .no} .no).established false = true ∧
    (j.mayOrder claim timing {plan with continuingOnOldTermsReasonableToLessor := .no} .no).established false = true ∧
    (j.mayOrder claim timing {plan with continuingOnOldTermsReasonableToLessor := .no,conditions := .adjusted .yes} .no).established = true := by decide

theorem formRefusalAndApplicationHaveDifferentTimeWindows :
    claim.requestedInTextForm.established = true ∧
    {claim with demand := {claim.demand with form := .no}}.requestedInTextForm.established false = true ∧
    (reasons.explained claim).established = true ∧
    ({reasons with suppliedWithoutUndueDelay := .no}.explained claim).established false = true ∧
    (claim.lessorMayRefuse timing .yes).established = true ∧
    (j.mayOrder claim timing plan .yes).established = true ∧
    ({j with lessorRefusesBasedOnParagraphFive := .yes}.mayOrder claim timing plan .yes).established false = true ∧
    (({claim with demand := d "SPAET" parcel.tenant parcel.landlord (civil 2027 1 1)}).lessorMayRefuse timing .no).established = true ∧
    (cShort.lessorMayRefuse short .no).established false = true ∧
    (jShort.mayDecide cShort short).established = true ∧
    (late.lateAdmitted claim timing).established = true ∧
    ({late with neededToAvoidUndueHardship := .no}.mayDecide claim timing).established false = true := by decide

theorem waiverAndSpecialAdvantagesUseDifferentRules :
    clause.waiverAllowed.established = true ∧
    {clause with clause := .waiver .professionalPachtConciliation .yes}.waiverAllowed.established = true ∧
    {clause with clause := .waiver .elsewhere .yes}.waiverAllowed.established false = true ∧
    {clause with clause := .waiver .court .no}.waiverAllowed.established false = true ∧
    clause.inducementInvalid.established false = true ∧
    {clause with clause := .specialDisadvantageForNonexercise}.inducementInvalid.established = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPC-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "ACKER-WIRTSCHAFTSGRUNDLAGE" "Pächter benötigt gerade den Acker für seinen existenztragenden Betrieb. Das Landwirtschaftsgericht kann den Südacker bis zur gesetzlichen Obergrenze zusprechen." (claimFindings claim timing plan j .no false),
  row "BETRIEB-ERNEUTES-VERLANGEN" "Bei der Betriebspacht bildet der Betrieb als solcher die wirtschaftliche Grundlage. Der Pächter beantragt erneut angemessene Fortsetzung." (claimFindings business timing plan j .no true),
  row "HAERTE-NICHT-BEJAHT" "Die Interessenabwägung ergibt keine ungerechtfertigte Härte." (claimFindings {claim with unexcusedHardshipAfterBalancing := .no} timing plan j .no false),
  row "EIGENE-KUENDIGUNG" "Der Pächter hat selbst gekündigt." (claimFindings {claim with tenantGaveEffectiveNotice := .yes} timing plan j .no false),
  row "AUSSERORDENTLICHES-RECHT-593A" "Die Befugnis zur außerordentlichen Kündigung nach § 593a ist belegt." (claimFindings {claim with lessorMayTerminateUnder593a := .yes} timing plan j .no false),
  row "ZWOELF-JAHRE-ACKER" "Für die gewöhnliche Grundstückspacht wurden genau zwölf Jahre vereinbart." (claimFindings atTwelve timing plan j .no false),
  row "ACHTZEHN-JAHRE-BETRIEB" "Die Parteien vereinbarten Betriebspacht für genau achtzehn Jahre." (claimFindings atEighteen timing plan j .no false),
  row "VORUEBERGEHENDE-PACHT" "Der Verpächter überließ den Acker vorübergehend und will ihn anschließend selbst bewirtschaften."
    (claimFindings {claim with onlyTemporaryPacht := .yes,lessorPlansOwnUse := .yes} timing plan j .no false),
  row "FORTSETZUNG-UEBER-OBERGRENZE" "Der gerechtfertigte Teilanspruch reicht nach dem Antrag über die absolute Zwölfjahresgrenze hinaus."
    (claimFindings claim timing {plan with untilAt := civil 2030 1 2} j .no false),
  row "BEDINGUNGEN-ANPASSEN" "Die bisherigen Bedingungen sind unzumutbar. Die konkret vorgeschlagene Anpassung ist angemessen."
    (claimFindings claim timing {plan with continuingOnOldTermsReasonableToLessor := .no,conditions := .adjusted .yes} j .no false),
  row "AUSKUNFT-ERTEILT" "Der Verpächter verlangt Auskunft über das Fortsetzungsverlangen. Der Pächter antwortet unverzüglich." (reasonFindings reasons claim),
  row "AUSKUNFT-VERSPAETET" "Der Pächter erteilt Auskunft erst nach einer nicht gerechtfertigten Verzögerung." (reasonFindings {reasons with suppliedWithoutUndueDelay := .no} claim),
  row "ABLEHNUNG-NACH-ANFRAGE" "Der Pächter hatte die ordnungsgemäße Fortsetzungsanfrage abgelehnt. Der Verpächter macht von seiner Ablehnungsbefugnis Gebrauch."
    (claimFindings claim timing plan {j with lessorRefusesBasedOnParagraphFive := .yes} .yes false),
  row "ABLEHNUNGSBEFUGNIS-NICHT-AUSGEUEBT" "Der Verpächter durfte ablehnen, hat die Befugnis aber nicht ausgeübt. Die Parteien streiten über die Dauer."
    (claimFindings claim timing plan j .yes false),
  row "KURZE-KUENDIGUNGSFRIST" "Die vereinbarte Kündigungsfrist beträgt zwölf Monate. Verlangen und Antrag gehen am letzten Tag der jeweiligen Frist ein."
    (claimFindings cShort short plan jShort .no false),
  row "HAERTEZULASSUNG" "Gericht lässt den verspäteten Antrag noch während laufender Pacht zur Vermeidung einer unbilligen Härte zu."
    (claimFindings claim timing plan late .no false),
  row "KEIN-HAERTEGRUND-FUER-ZULASSUNG" "Der Antrag ist zu spät. Eine unbillige Härte der Versagung ist ausgeschlossen."
    (claimFindings claim timing plan {late with neededToAvoidUndueHardship := .no} .no false),
  row "GERICHTLICHER-VERZICHT" "Die Parteien legen ihren Pachtstreit vor Gericht bei. Dabei erklärt der Pächter einen Verzicht." (clauseFindings clause),
  row "PRIVATER-VERZICHT" "Die Parteien vereinbaren einen Verzicht außerhalb der gesetzlich genannten Stellen." (clauseFindings {clause with clause := .waiver .elsewhere .yes}),
  row "NACHTEIL-FUER-NICHTAUSUEBUNG" "Ein besonderer Vertragsnachteil ist an die Nichtausübung eines gesetzlichen Fortsetzungsrechts geknüpft."
    (clauseFindings {clause with clause := .specialDisadvantageForNonexercise})]

end Examples

def package : Package := ⟨"land-pacht-continuation","Fortsetzung der Landpacht nach § 595 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtContinuation
