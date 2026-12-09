import GermanLegalLean.Statutes.BGB.ConsumerGoodsDigitalElements

namespace GermanLegalLean.BGB.ConsumerPurchaseTerms

open PurchaseDefectRemediesAndLimitation (ClaimRef StatutoryScope sameSale)
open PurchaseProductConformity (Deviation Examination Requirement)
open DigitalProductConformity (UpdateRef)
open PerformanceBreach (Occurrence Record)

abbrev ordinarySource := "bgb.476.1.1.prior-detrimental-terms-cannot-be-invoked"
abbrev objectiveSource := "bgb.476.1.2.objective-deviation-only-for-named-requirements"
abbrev objectiveNoticeSource := "bgb.476.1.2.1.notice-for-the-specific-objective-deviation"
abbrev objectiveAgreementSource := "bgb.476.1.2.2.express-and-separate-agreement-for-the-specific-objective-deviation"
abbrev limitScopeSource := "bgb.476.2.1.protected-limitation-for-section-437-claims"
abbrev newMinimumSource := "bgb.476.2.1.two-year-floor-for-new-goods"
abbrev usedMinimumSource := "bgb.476.2.1.one-year-floor-for-used-goods"
abbrev limitNoticeSource := "bgb.476.2.2.1.prior-notice-of-this-shortening"
abbrev limitAgreementSource := "bgb.476.2.2.2.express-separate-agreement-on-this-shortening"
abbrev damagesSource := "bgb.476.3.1.damages-exception-for-1-and-2"
abbrev unfairTermsSource := "bgb.476.3.1.unfair-terms-review-remains"
abbrev circumventionSource := "bgb.476.4.1.circumvention-preserves-each-protection"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

structure Subject where
  purchase : ConsumerGoodsDelivery.Facts
  statutory : StatutoryScope
  part : String
  defect : String
  deriving Repr

def Subject.scope (c : Subject) (source : String) : Guard :=
  let statutory := c.purchase.toStatutoryScope c.statutory
  .all [c.purchase.supplementary, .check "Kaufrechts- und Verbraucherakte betreffen genau denselben Kauf und denselben Zeitpunkt"
      (sameSale c.purchase.sale c.statutory.sale && !c.part.isEmpty && !c.defect.isEmpty),
    statutory.current source, statutory.setting true source]

structure TermRef where
  sale : String
  part : String
  id : String
  deriving Repr, BEq

def TermRef.scope (t : TermRef) (c : Subject) : Guard :=
  .check "Klausel und betroffener Vertragsbestandteil sind dem bezeichneten Kauf genau zugeordnet"
    (!t.id.isEmpty && t.sale == c.purchase.sale.id && t.part == c.part)

inductive Channel where
  | remedies | limitation
  deriving Repr, BEq

inductive Form where
  | agreement
  | alternativeDesign (reference : TermRef) (evaded : Channel) (legalCircumvention : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Form.circumvents (form : Form) (ref : TermRef) (channel : Channel) : Guard :=
  match form with
  | .alternativeDesign target evaded effectiveness => .all [
      .check "Anderweitige Gestaltung betrifft diese Klausel, diesen Kaufteil und genau den geprüften Schutzkanal" (ref == target && evaded == channel),
      premise circumventionSource "Gerade diese Schutzregel wird durch die anderweitige Gestaltung umgangen" effectiveness]
  | .agreement | .outside => .bottom
  | .unknown => unresolved circumventionSource "Ob eine anderweitige Gestaltung den konkreten gesetzlichen Schutz umgeht"
  | .disputed => premise circumventionSource "Umgehungswirkung der anderweitigen Gestaltung ist streitig" .disputed

def Form.operates (form : Form) (ref : TermRef) (channel : Channel) : Guard :=
  match form with
  | .agreement => .top
  | _ => form.circumvents ref channel

structure Term where
  reference : TermRef
  consumer : String
  trader : String
  operative : Occurrence
  hasTermsOfThisSale : Evidence := .unknown
  form : Form := .unknown
  deriving Repr

def Term.scope (t : Term) (c : Subject) (source : String) : Guard :=
  let sale := c.purchase.sale
  .all [c.scope source, t.reference.scope c,
    .check "Verbraucher und Unternehmer der bezeichneten Abrede sind die Parteien dieses Kaufs"
      (t.consumer == sale.buyer && t.trader == sale.seller && !t.operative.name.isEmpty),
    t.operative.observed sale.asOf "Abrede oder Gestaltung ist tatsächlich vorgenommen" [source],
    premise source "Die konkrete Abrede oder Gestaltung ist diesem Verbrauchsgüterkauf rechtlich zugeordnet" t.hasTermsOfThisSale]

structure ConsumerDeclaration where
  reference : TermRef
  consumer : String
  event : Occurrence
  deriving Repr

def ConsumerDeclaration.binds (d : ConsumerDeclaration) (c : Subject) (t : Term) : Guard :=
  .check "Verbrauchererklärung gehört genau zu dieser Abrede und stammt vom Verbraucher dieses Kaufs"
    (d.reference == t.reference && d.consumer == c.purchase.sale.buyer && !d.event.name.isEmpty &&
      d.event.atTime ≤ t.operative.atTime)

def ConsumerDeclaration.confirms (d : ConsumerDeclaration) (e : Occurrence) (c : Subject) (t : Term) (source : String) : Guard :=
  .all [d.binds c t, .check "Der Abweichungsbefund verwendet dasselbe Ereignis der Verbraucherklärung"
      (d.event.name == e.name && d.event.atTime == e.atTime),
    d.event.observed c.purchase.sale.asOf "Rechtlich einschlägige Erklärung des Verbrauchers zu dieser Abrede" [source]]

structure DefectNotice where
  sale : String
  part : String
  defect : String
  trader : String
  receipt : Occurrence
  notifiedTheTraderOfThisDefect : Evidence := .unknown
  receivedByConclusionAtSameTick : Evidence := .unknown
  deriving Repr

def DefectNotice.reachedByConclusion (m : DefectNotice) (t : Term) (c : Subject) : Guard :=
  let sale := c.purchase.sale
  .all [.check "Mitteilung betrifft denselben Kaufteil und genau diesen Mangel und ist an dessen Unternehmer adressiert"
      (m.sale == sale.id && m.part == c.part && m.defect == c.defect && m.trader == sale.seller),
    m.receipt.observed sale.asOf "Mitteilung dieses Mangels an den Unternehmer" [ordinarySource, limitScopeSource],
    premise ordinarySource "Übermittlung war rechtlich eine Mitteilung genau dieses Mangels an den Unternehmer" m.notifiedTheTraderOfThisDefect,
    premise ordinarySource "Diese Mängelmitteilung war beim Abschluss der Abrede bereits wirksam"
      (if m.receipt.atTime < t.operative.atTime then .yes else
        if m.receipt.atTime == t.operative.atTime then m.receivedByConclusionAtSameTick else .no)]

inductive ConsumerProvision where
  | section474 | section475 | section475a | section475b | section475c | section475d | section475e
  | section476 | section477 | section478 | section479
  deriving Repr

inductive CoveredRule where
  | section433 | section434 | section435 | section437 | section439 | section440 | section441 | section443
  | consumerSubtitle (provision : ConsumerProvision)
  | other | unknown | disputed
  deriving Repr

def CoveredRule.protected : CoveredRule → Guard
  | .section433 | .section434 | .section435 | .section437 | .section439 | .section440 | .section441 | .section443
  | .consumerSubtitle _ => .top
  | .other => .bottom
  | .unknown => unresolved ordinarySource "Rechtlich betroffene Vorschrift ist dem Schutzkatalog zugeordnet"
  | .disputed => premise ordinarySource "Zuordnung der nachteilig abbedungenen Vorschrift ist streitig" .disputed

inductive UpdateAlteration where
  | identifiedUpdate
  | expectedDuration (belongsTo475bFour : Evidence)
  | informationRequirement (belongsTo475bFour : Evidence)
  deriving Repr

inductive ObjectiveTerm where
  | goods (examination : Examination) (feature : String) (requirement : Requirement) (deviation : Deviation)
      (consumerDeclaration : ConsumerDeclaration)
  | update (examination : ConsumerGoodsDigitalElements.Facts) (reference : UpdateRef) (feature : String)
      (deviation : ConsumerGoodsDigitalElements.UpdateDeviation) (aspect : UpdateAlteration)
      (consumerDeclaration : ConsumerDeclaration)
  | outside | unknown | disputed
  deriving Repr

def ObjectiveTerm.sameAgreement (o : ObjectiveTerm) (c : Subject) (t : Term) : Guard :=
  match o with
  | .goods sale feature requirement deviation actual => .all [
      .check "Befund bezeichnet dieselbe Abrede, das betreffende Merkmal und genau diese Kaufakte"
        (sameSale c.purchase.sale sale.sale && sale.setting == .consumerGoodsSale && deviation.id == t.reference.id &&
          deviation.saleId == sale.sale.id && deviation.thing == sale.sale.thing &&
          deviation.targetsFeature == feature && deviation.targetKind == requirement),
      match deviation.declarationOfConsumer with
      | some e => actual.confirms e c t objectiveNoticeSource
      | none => unresolved objectiveNoticeSource "Verbrauchererklärung zu dieser konkreten Abweichungsabrede"]
  | .update sale ref feature deviation _ actual => .all [
      .check "Befund bezeichnet genau das digitale Merkmal und dieselbe Abrede im Kauf"
        (sameSale c.purchase.sale sale.context.sale && sale.context.unit == ref.unit && !ref.id.isEmpty &&
          deviation.ref == ref && deviation.feature == feature && !feature.isEmpty &&
          deviation.agreement.name == t.operative.name && deviation.agreement.atTime == t.operative.atTime),
      actual.confirms deviation.consumerDeclaration c t objectiveNoticeSource]
  | .outside => .bottom
  | .unknown => unresolved objectiveSource "Zuordnung der Abweichung zur bezeichneten Abrede"
  | .disputed => premise objectiveSource "Zuordnung des Befunds zur Abweichungsabrede ist streitig" .disputed

def ObjectiveTerm.targets (o : ObjectiveTerm) (c : Subject) (t : Term) : Guard :=
  .all [o.sameAgreement c t, match o with
  | .goods sale feature requirement deviation _ => .all [
      deviation.inScope sale feature requirement, sale.featureApplicable requirement,
      premise objectiveSource "Das bezeichnete Merkmal ist Teil der im Kauf getroffenen objektiven Abweichungsabrede"
        deviation.agreedAsPartOfContract]
  | .update sale ref feature _ aspect _ => .all [
      sale.goodsScope,
      match aspect with
      | .identifiedUpdate =>
        match sale.updates.filter (fun row => row.ref == ref && row.feature == feature && row.basis == .objective) with
        | [row] => premise objectiveSource "Es wird gerade die objektive Pflicht aus § 475b Absatz 4 betroffen" row.requiredOrAgreed
        | [] => .deny (premise objectiveSource "Objektive Updatepflichten sind für dieses Merkmal vollständig geprüft" sale.objectiveUpdatesReviewed)
        | _ => premise objectiveSource "Betroffene objektive Updatepflicht ist in der Akte mehrfach ausgewiesen" .disputed
      | .expectedDuration linked => premise objectiveSource
          "Genau dieses Merkmal bestimmt die gesetzlich erwartbare Aktualisierungsdauer nach § 475b Absatz 4" linked
      | .informationRequirement linked => premise objectiveSource
          "Genau dieses Merkmal betrifft die gesetzliche Unterrichtung über Aktualisierungen nach § 475b Absatz 4" linked]
  | .outside => .bottom
  | .unknown => unresolved objectiveSource "Merkmal nach § 434 Absatz 3 oder § 475b Absatz 4"
  | .disputed => premise objectiveSource "Zuordnung zu einer bestimmten objektiven Anforderung ist streitig" .disputed]

private def earlier (src label : String) (first next : Tick) (onTie : Evidence) : Guard :=
  premise src label (if first < next then .yes else if first == next then onTie else .no)

def ObjectiveTerm.notice (o : ObjectiveTerm) (c : Subject) (t : Term) : Guard :=
  let sale := c.purchase.sale
  let ordered (a b : Occurrence) := Guard.all [
    a.observed sale.asOf "Besondere Information zum konkret bezeichneten abweichenden Merkmal" [objectiveNoticeSource],
    b.observed sale.asOf "Rechtlich einschlägige Vertragserklärung des betreffenden Verbrauchers" [objectiveNoticeSource],
    .check "Verbrauchererklärung gehört zeitlich zu dieser Abweichungsabrede" (b.atTime ≤ t.operative.atTime),
    earlier objectiveNoticeSource "Der Hinweis geht der Verbrauchererklärung voraus" a.atTime b.atTime .no]
  match o with
  | .goods exam _ _ deviation _ =>
    if t.operative.atTime == sale.conclusion.atTime then deviation.noticeGiven exam
    else match deviation.notice, deviation.declarationOfConsumer with
      | some advisory, some declaration => .all [
          .check "Besondere Information betrifft denselben Vertrag, dasselbe Merkmal und den Verbraucher"
            (advisory.saleId == sale.id && advisory.feature == deviation.targetsFeature && advisory.informedBuyer == sale.buyer),
          ordered advisory.event declaration,
          premise objectiveNoticeSource "Eigens gerade über die Abweichung dieses Merkmals informiert" advisory.particularlyInformedAboutSpecificDeviation]
      | _, _ => unresolved objectiveNoticeSource "Mitteilung und Verbrauchererklärung für diese spätere Vertragsabrede"
  | .update _ _ _ a _ _ => .all [
      .check "Gesonderte Offenlegung adressiert genau den Käufer dieses Kaufs" (a.consumer == sale.buyer && a.seller == sale.seller),
      ordered a.disclosure a.consumerDeclaration,
      premise objectiveNoticeSource "Eigens gerade über die Abweichung dieses Merkmals informiert" a.informedSpecifically]
  | .outside => .bottom
  | .unknown => unresolved objectiveNoticeSource "Vorherige eigene Information über die bestimmte objektive Abweichung"
  | .disputed => premise objectiveNoticeSource "Besonderer Vorabhinweis zur objektiven Abweichung ist streitig" .disputed

def ObjectiveTerm.separateAgreement (o : ObjectiveTerm) (c : Subject) (t : Term) : Guard :=
  let special express separate := Guard.all [
    .check "Abweichung gehört zum Kaufvertrag oder einer späteren Abrede desselben Kaufs"
      (c.purchase.sale.conclusion.atTime ≤ t.operative.atTime),
    premise objectiveAgreementSource "Abweichung gerade dieses Merkmals ist ausdrücklich vereinbart" express,
    premise objectiveAgreementSource "Abweichung gerade dieses Merkmals ist gesondert vereinbart" separate]
  match o with
  | .goods _ _ _ a _ => special a.expresslyAgreed a.separatelyAgreed
  | .update _ _ _ a _ _ => special a.expresslyAgreed a.separatelyAgreed
  | .outside => .bottom
  | .unknown => unresolved objectiveAgreementSource "Ausdrückliche gesonderte Vereinbarung genau dieser Abweichung"
  | .disputed => premise objectiveAgreementSource "Ausdrückliche gesonderte Vereinbarung der Abweichung ist streitig" .disputed

def ObjectiveTerm.permitted (o : ObjectiveTerm) (c : Subject) (t : Term) : Guard :=
  .all [o.targets c t, o.notice c t, o.separateAgreement c t,
    match o with
    | .goods _ _ _ deviation _ => .all [
        premise objectiveAgreementSource "Sonstige rechtliche Anforderungen an diese Abrede sind erfüllt" deviation.validOnOtherGrounds,
        premise objectiveSource "Widerspruchsfreiheit der gesonderten Angaben zur Reihenfolge der Mängelmitteilung"
          (match deviation.agreedBeforeDefectReported with
           | .no | .disputed => .disputed
           | .yes | .unknown => .yes)]
    | .update exam reference feature deviation _ _ =>
      if t.operative.atTime == c.purchase.sale.conclusion.atTime then deviation.valid exam.context reference feature
      else premise objectiveAgreementSource "Sonstige rechtliche Anforderungen an diese Abrede sind erfüllt" deviation.noOtherLegalObstacle
    | _ => .top]

inductive ShortenedDuration where
  | legalMonths (number : Nat) (countsFromTheStatutoryStart : Evidence)
  | calendar (statutoryStart lastAgreedDay : Deadlines.Date) (boundsCoverThisTermAndClaim : Evidence)
  | unknown | disputed
  deriving Repr

def ShortenedDuration.lessThan (d : ShortenedDuration) (months : Nat) (source : String) : Guard :=
  match d with
  | .legalMonths count anchored =>
      if anchored == .yes then .check "Vereinbarte Frist in rechtlich bestimmten Monaten liegt unter dem Mindestmaß" (count < months)
      else premise source "Rechtlich gemessene Monatsdauer ab dem gesetzlichen Beginn dieses Anspruchs fehlt oder ist streitig"
        (if anchored == .disputed then .disputed else .unknown)
  | .calendar start agreedEnd identified =>
    if identified == .yes then
      match (Deadlines.evaluate .statute (.period start .event (.months months) .other)).lastDay? with
      | some minimum => .check s!"Vereinbartes Ende liegt vor dem gesetzlichen Mindestkalendertag {Deadlines.dateText minimum}"
          ((compare agreedEnd minimum).isLT)
      | none => unresolved source "Letzter Tag des gesetzlich laufenden Mindestzeitraums"
    else premise source "Zuordnung von gesetzlichem Beginn und vereinbartem Ende zum geprüften Anspruch ist offen oder streitig"
      (if identified == .disputed then .disputed else .unknown)
  | .unknown => unresolved source "Vergleichbare rechtliche Dauer ab dem gesetzlichen Fristbeginn"
  | .disputed => premise source "Die rechtlich anzusetzende verkürzte Frist ist streitig" .disputed

inductive GoodsUse where
  | newGoods | usedGoods | unknown | disputed
  deriving Repr

def GoodsUse.used (kind : GoodsUse) : Guard :=
  premise usedMinimumSource "Der konkrete Kaufgegenstand ist als gebrauchte Ware eingeordnet" (match kind with
    | .usedGoods => .yes | .newGoods => .no | .unknown => .unknown | .disputed => .disputed)

structure ShorteningNotice where
  reference : TermRef
  claim : String
  consumer : String
  event : Occurrence
  specificallyExplainedThisShortening : Evidence := .unknown
  beforeDeclarationAtSameTick : Evidence := .unknown
  deriving Repr

structure LimitationTerm where
  claim : ClaimRef
  facilitatesLimitationOfThisClaim : Evidence := .unknown
  goodsUse : GoodsUse := .unknown
  duration : ShortenedDuration := .unknown
  notice : Record ShorteningNotice := {}
  declaration : Option ConsumerDeclaration := none
  incorporatedIntoTheSale : Evidence := .unknown
  expresslyAgreed : Evidence := .unknown
  separatelyAgreed : Evidence := .unknown
  deriving Repr

def LimitationTerm.scope (l : LimitationTerm) (c : Subject) : Guard := .all [
  .check "Verjährungsabrede betrifft denselben Anspruch im bezeichneten Kauf und denselben Mangel"
    (!l.claim.id.isEmpty && l.claim.sale == c.purchase.sale.id && l.claim.defect == c.defect),
  premise limitScopeSource "Geprüfter Verjährungsanspruch stammt aus § 437 Nummer 1 oder 3" l.claim.kind.within438,
  premise limitScopeSource "Der Anspruch ist für diese konkrete Verjährungsfrage rechtlich abgegrenzt"
    l.claim.legallyIdentifiedForLimitation,
  premise limitScopeSource "Die festgestellte Abrede erleichtert die Verjährung dieses Anspruchs"
    l.facilitatesLimitationOfThisClaim]

def LimitationTerm.tooShort (l : LimitationTerm) : Guard :=
  .any [l.duration.lessThan 12 usedMinimumSource,
    .all [.deny l.goodsUse.used, l.duration.lessThan 24 newMinimumSource]]

def LimitationTerm.priorNotice (l : LimitationTerm) (c : Subject) (t : Term) : Guard :=
  let sale := c.purchase.sale
  match l.declaration with
  | some d => .all [
      d.binds c t,
      d.event.observed sale.asOf "Vertragserklärung zur verkürzenden Abrede" [limitNoticeSource],
      l.notice.guard "Eigens erteilte, vorherige Information über diese Verjährungsverkürzung" [limitNoticeSource] fun n => .all [
        .check "Hinweis betrifft denselben Anspruch, dieselbe Abrede zum selben Bestandteil und denselben Verbraucher"
          (n.reference == t.reference && n.claim == l.claim.id && n.consumer == sale.buyer && !n.event.name.isEmpty),
        n.event.observed sale.asOf "Gesonderter Hinweis über diese Verjährungsverkürzung" [limitNoticeSource],
        earlier limitNoticeSource "Der Hinweis geht der betreffenden Vertragserklärung des Verbrauchers voraus"
          n.event.atTime d.event.atTime n.beforeDeclarationAtSameTick,
        premise limitNoticeSource "Eigens über die konkrete Verkürzung der Verjährung informiert"
          n.specificallyExplainedThisShortening]]
  | none => unresolved limitNoticeSource "Zeitpunkt und Zuordnung der Vertragserklärung zu genau dieser Abrede des Verbrauchers"

def LimitationTerm.separateAgreement (l : LimitationTerm) : Guard := .all [
  premise limitAgreementSource "Diese konkrete Verjährungsverkürzung ist im Vertrag enthalten" l.incorporatedIntoTheSale,
  premise limitAgreementSource "Diese konkrete Verjährungsverkürzung ist ausdrücklich vereinbart" l.expresslyAgreed,
  premise limitAgreementSource "Diese konkrete Verjährungsverkürzung ist gesondert vereinbart" l.separatelyAgreed]

structure DamagesEffect where
  reference : TermRef
  claim : ClaimRef
  onlyQualifiedDamagesEffect : Evidence := .unknown
  deriving Repr

def DamagesEffect.scope (e : DamagesEffect) (c : Subject) (t : Term) : Guard :=
  .all [.check "Ausschluss oder Beschränkung betrifft dieselbe Klauselwirkung und den konkreten Schadensersatzanspruch"
      (e.reference == t.reference && !e.claim.id.isEmpty && e.claim.sale == c.purchase.sale.id &&
        e.claim.defect == c.defect && e.claim.kind == .damages),
    premise damagesSource "Die konkrete Klauselwirkung betrifft ausschließlich diesen Schadensersatzanspruch" e.onlyQualifiedDamagesEffect]

inductive DamagesTreatment where
  | excludes (effect : DamagesEffect)
  | restricts (effect : DamagesEffect)
  | outside | unknown | disputed
  deriving Repr

def DamagesTreatment.exception (d : DamagesTreatment) (c : Subject) (t : Term) : Guard := match d with
  | .excludes e | .restricts e => e.scope c t
  | .outside => .bottom
  | .unknown => unresolved damagesSource "Rechtlich einschlägiger Ausschluss oder einschlägige Beschränkung gerade des Schadensersatzanspruchs"
  | .disputed => premise damagesSource "Rechtliche Einordnung als Schadensersatzausschluss oder -beschränkung ist streitig" .disputed

structure UnfairTermsEvidence where
  reference : TermRef
  reviewUnderSections307To309Applies : Evidence := .unknown
  failsThisContentReview : Evidence := .unknown
  deriving Repr

def UnfairTermsEvidence.adverse (a : UnfairTermsEvidence) (t : Term) : Guard := .all [
  .check "AGB-Kontrollbefund betrifft dieselbe Bedingung dieses Kaufs" (a.reference == t.reference),
  premise unfairTermsSource "Inhaltskontrolle nach §§ 307 bis 309 ist in diesem Zusammenhang anwendbar" a.reviewUnderSections307To309Applies,
  premise unfairTermsSource "Der konkret geprüfte Schadensersatzausschluss oder die -beschränkung scheitert an dieser Inhaltskontrolle"
    a.failsThisContentReview]

inductive Contents where
  | ordinary (rule : CoveredRule)
  | objective (specific : ObjectiveTerm)
  | shortening (limitation : LimitationTerm)
  | outside | unknown | disputed
  deriving Repr

structure Facts where
  subject : Subject
  term : Term
  contents : Contents
  disadvantage : Evidence := .unknown
  noticeOfDefect : Record DefectNotice := {}
  damages : DamagesTreatment := .unknown
  unfairTerms : Option UnfairTermsEvidence := none
  deriving Repr

def Facts.noticeBefore (f : Facts) : Guard :=
  f.noticeOfDefect.guard "Einschlägige Mängelmitteilung an den Unternehmer bis zum Abschluss der Abrede" [ordinarySource, limitScopeSource]
    (fun n => n.reachedByConclusion f.term f.subject)

def Facts.damagesInExaminedChannel (f : Facts) : Guard :=
  match f.contents with
  | .ordinary .section437 | .ordinary .section440 | .ordinary (.consumerSubtitle .section475d) => .top
  | .shortening d => .all [.check "Die betrachtete Verjährungsabrede betrifft gerade Schadensersatz" (d.claim.kind == .damages),
      match f.damages with
      | .excludes e | .restricts e => .check "Beide Prüfungen bezeichnen denselben Schadensersatzanspruch" (e.claim.id == d.claim.id)
      | _ => .top]
  | .unknown => unresolved damagesSource "Geprüfter Inhalt der Abrede ist als Schadensersatzwirkung noch einzuordnen"
  | .disputed => premise damagesSource "Die Zuordnung der Abrede zur Schadensersatzwirkung ist streitig" .disputed
  | _ => .bottom

def Facts.scopedDamages (f : Facts) : Guard :=
  .all [f.damagesInExaminedChannel, f.damages.exception f.subject f.term]

def Facts.preNotice (f : Facts) (channel : Channel) (source : String) : Guard :=
  .all [f.term.scope f.subject source, f.term.form.operates f.term.reference channel, .deny f.noticeBefore, .deny f.scopedDamages]

def Facts.objectiveScope (f : Facts) (source : String) : Guard := .all [f.preNotice .remedies source,
  match f.contents with
  | .objective specific => specific.targets f.subject f.term
  | .unknown => unresolved source "Vertraglich benannte objektive Anforderung"
  | .disputed => premise source "Einordnung der Abrede als objektive Anforderung ist streitig" .disputed
  | _ => .bottom]

def Facts.objectivePermission (f : Facts) : Guard := .all [f.objectiveScope objectiveSource,
  match f.contents with
  | .objective specific => specific.permitted f.subject f.term
  | .unknown => unresolved objectiveSource "Grundlage der möglichen Abweichung von konkreter objektiver Beschaffenheit oder Aktualisierung"
  | .disputed => premise objectiveSource "Die einschlägige Abweichungsabrede ist streitig" .disputed
  | _ => .bottom]

def Facts.nonReliance (f : Facts) : Guard := .all [
  f.preNotice .remedies ordinarySource,
  premise ordinarySource "Abweichung gereicht dem Verbraucher im geprüften Umfang zum Nachteil" f.disadvantage,
  match f.contents with
  | .ordinary rule => rule.protected
  | .objective specific => match specific with
    | .goods .. | .update .. =>
      let linked := specific.sameAgreement f.subject f.term
      if linked.established then .deny (specific.permitted f.subject f.term)
      else if linked.established false then unresolved ordinarySource "Ein eigener Abweichungsbefund für diese Abrede fehlt"
      else linked
    | .outside => .bottom
    | .unknown => unresolved ordinarySource "Vorschrift des Kaufrechts zur konkreten Abweichung"
    | .disputed => premise ordinarySource "Abbedungene objektive Pflicht ist streitig" .disputed
  | .outside | .shortening _ => .bottom
  | .unknown => unresolved ordinarySource "Normativ betroffener Vertragsinhalt"
  | .disputed => premise ordinarySource "Normativ betroffener Vertragsinhalt ist streitig" .disputed]

def Facts.limitationScope (f : Facts) (source : String) : Guard := .all [
  f.preNotice .limitation source,
  match f.contents with
  | .shortening l => l.scope f.subject
  | .unknown => unresolved source "Vertragliche Verjährungserleichterung für einen Anspruch aus § 437"
  | .disputed => premise source "Gegenstand der konkreten Verjährungserleichterung ist streitig" .disputed
  | _ => .bottom]

def Facts.limitation (f : Facts) (source : String) (predicate : LimitationTerm → Guard) : Guard := .all [
  f.limitationScope source,
  match f.contents with
  | .shortening l => predicate l
  | .unknown => unresolved source "Bestimmte Verjährungserleichterung"
  | .disputed => premise source "Verjährungsabrede ist streitig" .disputed
  | _ => .bottom]

def Facts.damagesException (f : Facts) : Guard := .all [f.term.scope f.subject damagesSource, f.scopedDamages]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.subject.purchase.sale.subject ++ ", Abrede " ++ f.term.reference.id ++ ", Teil " ++ f.subject.part
  let qualifiedObjective (source : String) (predicate : ObjectiveTerm → Guard) :=
    Guard.all [f.objectiveScope source, match f.contents with
      | .objective specific => predicate specific
      | .unknown => unresolved source "Objektive Abweichungsabrede für dieses Merkmal"
      | .disputed => premise source "Der konkret geprüfte Abweichungsinhalt ist streitig" .disputed
      | _ => .bottom]
  let properLimitationForm (l : LimitationTerm) := Guard.all [l.priorNotice f.subject f.term, l.separateAgreement]
  [finding "seller-cannot-invoke-detrimental-term" [ordinarySource] subject
      "Der Unternehmer kann sich wegen § 476 Absatz 1 Satz 1 auf die konkrete nachteilige Abweichung nicht berufen" f.nonReliance,
   finding "objective-deviation-permitted-for-specific-feature" [objectiveSource] subject
      "Die vertragliche Abweichung vor Mängelmitteilung ist für das konkret genannte objektive Merkmal gestützt" f.objectivePermission,
   finding "specific-objective-notice-given-in-time" [objectiveNoticeSource, PurchaseProductConformity.consumerNoticeSource] subject
      "Der Verbraucher wurde vor seiner Vertragserklärung eigens über die Abweichung des konkreten objektiven Merkmals informiert"
      (qualifiedObjective objectiveNoticeSource (·.notice f.subject f.term)),
   finding "objective-feature-separately-and-expressly-agreed" [objectiveAgreementSource, PurchaseProductConformity.consumerAgreementSource] subject
      "Die konkret bezeichnete objektive Abweichung wurde im Vertrag ausdrücklich sowie gesondert vereinbart"
      (qualifiedObjective objectiveAgreementSource (·.separateAgreement f.subject f.term)),
   finding "early-agreement-facilitates-section-437-limitation" [limitScopeSource] subject
      "Der besonders geschützte Anspruch aus § 437 ist Gegenstand der vor Mängelmitteilung getroffenen Verjährungsabrede" (f.limitationScope limitScopeSource),
   finding "shorter-than-two-years-for-new-goods" [newMinimumSource] subject
      "Bei nachweislich neuer Ware unterschreitet die Abrede die ab gesetzlichem Verjährungsbeginn laufende Zweijahresgrenze"
      (f.limitation newMinimumSource (fun l => .all [.deny l.goodsUse.used, l.duration.lessThan 24 newMinimumSource])),
   finding "shorter-than-one-year-for-used-goods" [usedMinimumSource] subject
      "Bei nachweislich gebrauchter Ware unterschreitet die Abrede die ab gesetzlichem Verjährungsbeginn laufende Einjahresgrenze"
      (f.limitation usedMinimumSource (fun l => .all [l.goodsUse.used, l.duration.lessThan 12 usedMinimumSource])),
   finding "prescription-shortening-falls-below-the-mandatory-minimum" [newMinimumSource, usedMinimumSource] subject
      "Die vor Mängelmitteilung getroffene Abrede unterschreitet die gesetzliche Mindestdauer im konkreten Anspruch"
      (f.limitation limitScopeSource (·.tooShort)),
   finding "particular-prior-notice-of-this-shortening" [limitNoticeSource] subject
      "Der Verbraucher wurde zur konkret vereinbarten Verkürzung der Verjährungsfrist eigens vor seiner Vertragserklärung informiert"
      (f.limitation limitNoticeSource (·.priorNotice f.subject f.term)),
   finding "shortening-separately-and-expressly-agreed" [limitAgreementSource] subject
      "Gerade diese Verjährungsverkürzung wurde im Vertrag ausdrücklich sowie gesondert vereinbart"
      (f.limitation limitAgreementSource (·.separateAgreement)),
   finding "prescription-shortening-ineffective-under-section-476" [limitScopeSource, newMinimumSource, usedMinimumSource,
     limitNoticeSource, limitAgreementSource] subject
      "Die vor Mängelmitteilung getroffene Verjährungsabrede ist wegen des unterschrittenen Mindestmaßes oder der fehlenden besonderen Voraussetzungen nach § 476 Absatz 2 unwirksam"
      (f.limitation limitScopeSource (fun l => .any [l.tooShort, .deny (properLimitationForm l)])),
   finding "prescription-shortening-clears-section-476-obstacles" [limitScopeSource, newMinimumSource, usedMinimumSource,
     limitNoticeSource, limitAgreementSource] subject
      "Der bezeichneten Verkürzung stehen die geprüften Anforderungen des § 476 Absatz 2 nicht entgegen"
      (f.limitation limitScopeSource (fun l => .all [.deny l.tooShort, properLimitationForm l])),
   finding "damages-exception-excludes-476-subsections-one-and-two" [damagesSource] subject
      "Auf den bezeichneten Ausschluss oder die bezeichnete Beschränkung des Schadensersatzanspruchs finden § 476 Absätze 1 und 2 keine Anwendung"
      f.damagesException,
   finding "damages-evidence-incompatible-with-claim-type" [damagesSource] subject
      "Die Angabe zum Ausschluss von Schadensersatz passt nicht zum bezeichneten Anspruch oder zur konkret geprüften Klauselwirkung"
      (.all [f.term.scope f.subject damagesSource, f.damages.exception f.subject f.term, .deny f.damagesInExaminedChannel]),
   finding "unfair-terms-review-still-relevant-for-damages" [unfairTermsSource] subject
      "Die Schranken aus §§ 307 bis 309 bleiben im Rahmen ihres Anwendungsbereichs für diese Schadensersatzklausel zu beachten"
      f.damagesException,
   finding "separately-reviewed-damages-term-fails-content-control" [unfairTermsSource] subject
      "Der exakt zugeordnete AGB-Befund beanstandet die Klausel über Schadensersatz"
      (.all [f.damagesException, match f.unfairTerms with
       | some review => review.adverse f.term
       | none => unresolved unfairTermsSource "Inhaltskontrollbefund zu dieser Schadensersatzklausel"]),
   finding "specific-circumvention-triggers-remedy-protection" [circumventionSource] subject
      "Die anderweitige Gestaltung ist weiterhin nach § 476 Absatz 1 auf die konkret umgangene Schutzregel zu prüfen"
      (.all [f.term.scope f.subject circumventionSource, f.term.form.circumvents f.term.reference .remedies]),
   finding "specific-circumvention-triggers-limitation-protection" [circumventionSource] subject
      "Die anderweitige Gestaltung ist weiterhin nach § 476 Absatz 2 auf die konkret umgangene Schutzregel zu prüfen"
      (.all [f.term.scope f.subject circumventionSource, f.term.form.circumvents f.term.reference .limitation])]

private def state (f : Facts) (id : String) : Option Evidence :=
  (f.rules.find? (·.id == id)).map fun row =>
    if row.guard.established then .yes else if row.guard.established false then .no else
    if row.guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

namespace Examples

open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PurchaseObligationsAndLegalDefects (Sale)
open ConsumerGoodsDigitalElements (GoodsContext)
open DigitalProductScope (LinkedThing)

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def day := Std.Time.PlainDate.ofYearMonthDayClip

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (dom : Std.Time.Day.Ordinal) (name : String) : DatedOccurrence :=
  let stamp : AvoidanceGrounds.Moment := ⟨day year month dom, 0⟩
  ⟨⟨name, stamp.tick?.getD 0, .yes⟩, stamp, .yes⟩

private def purchaseDay := dated 2026 10 18 "Verbraucherin und Verkäufer schließen den Kauf"
private def laterTerm := (dated 2026 11 13 "Vertragsparteien vereinbaren eine abweichende Regelung").occurrence
private def buyer := "Kim"
private def trader := "Pflegegeräte Nord"
private def item := "Pflegegerät H44"
private def product := "Software für die Abschaltung"
private def seller := "Digitalzentrum L"
private def sale : Sale := ⟨"Vertrag H44", trader, buyer, item, purchaseDay.occurrence,
  (dated 2026 12 3 "Beurteilter Stand der Schutzprüfung").occurrence.atTime, .yes, .no⟩
private def purchaser : ConsumerGoodsDelivery.Facts := {
  sale, roles := ⟨sale.id, buyer, trader, sale.conclusion.atTime, .yes, .yes, .given .yes, .given .yes, .yes⟩,
  movableThing := .yes, soldUnderEnforcementOrOtherJudicialMeasures := .no, auction := .nonAuction }
private def subject : Subject := ⟨purchaser, ⟨sale, some purchaseDay, .yes, .yes⟩, item,
  "Fehler der Abschaltfunktion"⟩
private def ref : TermRef := ⟨sale.id, item, "Abrede H44-S"⟩
private def term : Term := ⟨ref, buyer, trader, purchaseDay.occurrence, .yes, .agreement⟩
private def complete : Record α := ⟨none, .yes⟩
private def observed (event : α) : Record α := ⟨some event, .yes⟩
private def exclusion : Facts := ⟨subject, term, .ordinary .section439, .yes, complete, .outside, none⟩
private def guarantee := { exclusion with contents := .ordinary .section443 }
private def subtitle := { exclusion with contents := .ordinary (.consumerSubtitle .section475) }
private def unrelated := { exclusion with contents := .ordinary .other }
private def noDisadvantage := { exclusion with disadvantage := .no }
private def warinessOpen := { exclusion with disadvantage := .unknown }
private def uncertainNotice := { exclusion with noticeOfDefect := {} }
private def otherConsumer := { exclusion with term := { term with consumer := "Anderer Kunde" } }
private def buyerComplaint : DefectNotice := ⟨sale.id, item, subject.defect, trader,
  (dated 2026 11 7 "Mängelmitteilung erreicht den Verkäufer").occurrence, .yes, .unknown⟩
private def earlierComplaint : Facts := { exclusion with
  term := { term with operative := laterTerm }, noticeOfDefect := observed buyerComplaint }
private def wrongComplaint := { earlierComplaint with noticeOfDefect := observed { buyerComplaint with defect := "Fremder Kratzer" } }
private def wronglyReceivedComplaint := { earlierComplaint with noticeOfDefect := observed { buyerComplaint with trader := seller } }
private def sameMarkComplaint := { earlierComplaint with noticeOfDefect := observed { buyerComplaint with receipt := laterTerm } }
private def establishedEarlierInSameMark := { sameMarkComplaint with noticeOfDefect := observed { buyerComplaint with
  receipt := laterTerm, receivedByConclusionAtSameTick := .yes } }

private def qualityExam : Examination := ⟨sale, some purchaseDay.calendar.day, .yes,
  some (dated 2026 10 20 "Gefahrübergang").occurrence.atTime, .yes, .yes, .consumerGoodsSale⟩
private def buyerOffer := (dated 2026 10 16 "Verbraucherin gibt ihr Kaufangebot ab").occurrence
private def originalDeclaration : ConsumerDeclaration := ⟨ref, buyer, buyerOffer⟩
private def independentNote := (dated 2026 10 15 "Besonderer Hinweis auf Abweichung").occurrence
private def concreteQuality := "Auslieferung ohne bestimmte übliche Schutzanzeige"
private def deviation : Deviation := {
  id := ref.id, saleId := sale.id, thing := item, targetsFeature := concreteQuality, targetKind := .usualFunctionality,
  agreedAsPartOfContract := .yes, validOnOtherGrounds := .yes, agreedBeforeDefectReported := .yes,
  declarationOfConsumer := some buyerOffer, notice := some ⟨independentNote, sale.id, concreteQuality, buyer, .yes⟩,
  expresslyAgreed := .yes, separatelyAgreed := .yes }
private def withGoodsTerm (d : Deviation) (expected : Requirement := .usualFunctionality) : Facts := { exclusion with
  contents := .objective (.goods qualityExam concreteQuality expected d originalDeclaration) }
private def permittedQuality := withGoodsTerm deviation
private def wrongDepartureRecord := withGoodsTerm { deviation with id := "Abweichung einer anderen Klausel" }
private def genericQualityNotice := withGoodsTerm { deviation with notice := some ⟨independentNote, sale.id, concreteQuality, buyer, .no⟩ }
private def otherFeature := withGoodsTerm { deviation with notice := some ⟨independentNote, sale.id, "Format des Gehäuses", buyer, .yes⟩ }
private def delayedQualityNotice := withGoodsTerm { deviation with
  notice := some ⟨(dated 2026 10 17 "Hinweis nach Verbraucherangebot vor Verkäuferannahme").occurrence, sale.id, concreteQuality, buyer, .yes⟩ }
private def inseparateQuality := withGoodsTerm { deviation with separatelyAgreed := .no }
private def tacitQuality := withGoodsTerm { deviation with expresslyAgreed := .no }
private def unfinishedQuality := withGoodsTerm { deviation with notice := none }
private def contractOnly := withGoodsTerm { deviation with targetKind := .agreedFunctionality } .agreedFunctionality
private def amendingOffer := (dated 2026 11 12 "Verbraucherin erklärt Zustimmung zur Vertragsänderung").occurrence
private def amendingDeclaration : ConsumerDeclaration := ⟨ref, buyer, amendingOffer⟩
private def amendingDeviation : Deviation := { deviation with
  declarationOfConsumer := some amendingOffer,
  notice := some ⟨(dated 2026 11 11 "Zur Vertragsänderung gesondert hingewiesen").occurrence, sale.id, concreteQuality, buyer, .yes⟩ }
private def properlyInAmendment : Facts := { permittedQuality with
  term := { term with operative := laterTerm }
  contents := .objective (.goods qualityExam concreteQuality .usualFunctionality amendingDeviation amendingDeclaration) }
private def wrongAmendmentDeclaration : Facts := { properlyInAmendment with
  contents := .objective (.goods qualityExam concreteQuality .usualFunctionality amendingDeviation
    { amendingDeclaration with reference := { ref with id := "Andere Vertragsänderung" } }) }
private def wrongAmendmentEvent : Facts := { properlyInAmendment with
  contents := .objective (.goods qualityExam concreteQuality .usualFunctionality
    { amendingDeviation with declarationOfConsumer := some (dated 2026 11 12 "Ein anderer Verbrauchervorgang").occurrence }
    amendingDeclaration) }

private def linked : LinkedThing := {
  id := item, relation := .connected, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .no,
  whichDigitalSupplySellerOwesIsInDoubt := .no, thingAlsoCoveredByThisContract := .yes }
private def digital : DigitalProductScope.Context := {
  contract := purchaser.roles, asOf := sale.asOf,
  product := { id := product, kind := .service { enablesProcessing := .yes }, objectOfPromisedSupplyByTrader := .yes, carrier := .noPhysicalCarrier },
  price := .monetary, transition := .contractFrom2022, linked := .linked linked }
private def goodsCtx : GoodsContext := ⟨purchaser, some purchaseDay, digital, none⟩
private def updateRef : UpdateRef := ⟨goodsCtx.unit, "Sicherheitsupdate Schaltfunktion"⟩
private def objectiveUpdate : ConsumerGoodsDigitalElements.UpdateRecord := {
  ref := updateRef, feature := "Aktualisierung der Abschaltautomatik", basis := .objective,
  becameRelevant := (dated 2026 10 30 "Aktualisierungsbedarf").occurrence, requiredOrAgreed := .yes }
private def goodsDigital : ConsumerGoodsDigitalElements.Facts := {
  context := goodsCtx, part := .thing, undertaking := .byThirdParty seller .yes, updates := [objectiveUpdate],
  objectiveUpdatesReviewed := .yes }
private def updateDeviation : ConsumerGoodsDigitalElements.UpdateDeviation := {
  ref := updateRef, feature := objectiveUpdate.feature, seller := trader, consumer := buyer,
  disclosure := independentNote, consumerDeclaration := buyerOffer, agreement := purchaseDay.occurrence,
  informedSpecifically := .yes, expresslyAgreed := .yes, separatelyAgreed := .yes, noOtherLegalObstacle := .yes }
private def objectiveDigital (f : ConsumerGoodsDigitalElements.Facts) (d : ConsumerGoodsDigitalElements.UpdateDeviation)
    (aspect : UpdateAlteration := .identifiedUpdate) : Facts := { exclusion with
  contents := .objective (.update f d.ref d.feature d aspect originalDeclaration) }
private def permittedUpdate := objectiveDigital goodsDigital updateDeviation
private def wrongDuty := objectiveDigital { goodsDigital with updates := [{ objectiveUpdate with basis := .contractual }] } updateDeviation
private def updateNotYetFound := objectiveDigital { goodsDigital with updates := [], objectiveUpdatesReviewed := .unknown } updateDeviation
private def durationTerm := objectiveDigital goodsDigital { updateDeviation with feature := "Verkürzung der gesetzlich erwartbaren Aktualisierungsdauer" }
  (.expectedDuration .yes)
private def durationNotQualified := objectiveDigital goodsDigital { updateDeviation with feature := "Verkürzung der gesetzlich erwartbaren Aktualisierungsdauer" }
  (.expectedDuration .unknown)
private def informationTerm := objectiveDigital goodsDigital { updateDeviation with feature := "Veränderte Unterrichtung über Sicherheitsupdates" }
  (.informationRequirement .yes)

private def claim : ClaimRef := ⟨"Anspruch auf Nachbesserung H44", sale.id, subject.defect, .cure, .yes⟩
private def limitedNotice : ShorteningNotice := ⟨ref, claim.id, buyer, independentNote, .yes, .unknown⟩
private def clockChange : LimitationTerm := {
  claim, facilitatesLimitationOfThisClaim := .yes, goodsUse := .usedGoods, duration := .legalMonths 12 .yes,
  notice := observed limitedNotice, declaration := some ⟨ref, buyer, buyerOffer⟩,
  incorporatedIntoTheSale := .yes, expresslyAgreed := .yes, separatelyAgreed := .yes }
private def withLimitation (l : LimitationTerm) : Facts := { exclusion with contents := .shortening l }
private def usedExact := withLimitation clockChange
private def usedBelow := withLimitation { clockChange with duration := .legalMonths 11 .yes }
private def newBelow := withLimitation { clockChange with goodsUse := .newGoods, duration := .legalMonths 23 .yes }
private def newExact := withLimitation { clockChange with goodsUse := .newGoods, duration := .legalMonths 24 .yes }
private def belowUnknownGoods := withLimitation { clockChange with goodsUse := .unknown, duration := .legalMonths 11 .yes }
private def betweenWithUnknownGoods := withLimitation { clockChange with goodsUse := .unknown, duration := .legalMonths 18 .yes }
private def aboveWithUnknownGoods := withLimitation { clockChange with goodsUse := .unknown, duration := .legalMonths 25 .yes }
private def startsOnOtherDate := withLimitation { clockChange with goodsUse := .newGoods, duration := .legalMonths 24 .no }
private def exactCalendar := withLimitation { clockChange with
  goodsUse := .newGoods
  duration := .calendar (day 2026 10 20) (day 2028 10 20) .yes
}
private def earlyCalendar := withLimitation { clockChange with
  goodsUse := .newGoods
  duration := .calendar (day 2026 10 20) (day 2028 10 19) .yes
}
private def claimOutside := withLimitation { clockChange with claim := { claim with kind := .withdrawal } }
private def otherLimitationDefect := withLimitation { clockChange with claim := { claim with defect := "Anderes Verfahren" } }
private def noFacilitation := withLimitation { clockChange with facilitatesLimitationOfThisClaim := .no }
private def minimumOpen := withLimitation { clockChange with duration := .unknown }
private def noNotice := withLimitation { clockChange with notice := complete }
private def uncertainShorteningNotice := withLimitation { clockChange with notice := {} }
private def noticeForOtherClaim := withLimitation { clockChange with notice := observed { limitedNotice with claim := "Anspruch H43" } }
private def noticeAfterOffer := withLimitation { clockChange with notice := observed { limitedNotice with
  event := (dated 2026 10 17 "Hinweis nach dem Verbraucherangebot").occurrence } }
private def shorteningSameMark := withLimitation { clockChange with notice := observed { limitedNotice with event := buyerOffer } }
private def inseparateShortening := withLimitation { clockChange with separatelyAgreed := .no }
private def tacitShortening := withLimitation { clockChange with expresslyAgreed := .no }
private def postComplaintShortening := { usedBelow with
  term := earlierComplaint.term, noticeOfDefect := earlierComplaint.noticeOfDefect }

private def damagesClaim : ClaimRef := { claim with id := "Schadensersatzanspruch H44", kind := .damages }
private def damageEffect : DamagesEffect := ⟨ref, damagesClaim, .yes⟩
private def onlyDamages := { exclusion with contents := .ordinary .section437, damages := .excludes damageEffect }
private def shortenedDamages := { (withLimitation { clockChange with
  claim := damagesClaim
  duration := .legalMonths 1 .yes
}) with damages := .restricts damageEffect }
private def wrongClaimInDamagesException := { shortenedDamages with
  damages := .restricts { damageEffect with claim := { damagesClaim with id := "Fremder Schadensersatzanspruch" } } }
private def incompatibleDamageDesignation := { exclusion with damages := .excludes damageEffect }
private def agbsFail := { onlyDamages with unfairTerms := some ⟨ref, .yes, .yes⟩ }
private def agbsOtherClause := { onlyDamages with unfairTerms := some ⟨{ ref with id := "Andere Klausel" }, .yes, .yes⟩ }
private def labelsOnly := { exclusion with damages := .restricts { damageEffect with onlyQualifiedDamagesEffect := .no } }
private def uncertainDamageQualification := { onlyDamages with damages := .unknown }
private def evasion : Facts := { exclusion with term := { term with form := .alternativeDesign ref .remedies .yes } }
private def evasionUnrelated := { evasion with term := { term with form := .alternativeDesign ref .limitation .yes } }
private def circumventMinimum := { usedBelow with term := { term with form := .alternativeDesign ref .limitation .yes } }
private def circumventionOpen := { usedBelow with term := { term with form := .alternativeDesign ref .limitation .unknown } }
private def evasiveDamages := { evasion with contents := .ordinary .section437, damages := .excludes damageEffect }

private abbrev bar := "seller-cannot-invoke-detrimental-term"
private abbrev objection := "objective-deviation-permitted-for-specific-feature"
private abbrev noted := "specific-objective-notice-given-in-time"
private abbrev specified := "objective-feature-separately-and-expressly-agreed"
private abbrev protectedClaim := "early-agreement-facilitates-section-437-limitation"
private abbrev tooShort := "prescription-shortening-falls-below-the-mandatory-minimum"
private abbrev invalidShortening := "prescription-shortening-ineffective-under-section-476"
private abbrev clears := "prescription-shortening-clears-section-476-obstacles"
private abbrev informed := "particular-prior-notice-of-this-shortening"
private abbrev damagesExempt := "damages-exception-excludes-476-subsections-one-and-two"

theorem prior_detrimental_deviation_is_limited_to_the_statutory_catalogue :
    state exclusion bar = some .yes ∧ state guarantee bar = some .yes ∧ state subtitle bar = some .yes ∧
    state unrelated bar = some .no ∧ state noDisadvantage bar = some .no ∧
    state warinessOpen bar = some .unknown ∧ state otherConsumer bar = some .no := by decide

theorem prior_notice_of_this_defect_changes_only_the_correct_relationship :
    state earlierComplaint bar = some .no ∧ state wrongComplaint bar = some .yes ∧
    state wronglyReceivedComplaint bar = some .yes ∧ state uncertainNotice bar = some .unknown ∧
    state sameMarkComplaint bar = some .unknown ∧ state establishedEarlierInSameMark bar = some .no := by decide

theorem objective_goods_deviation_requires_notice_before_the_buyers_declaration :
    state permittedQuality objection = some .yes ∧ state permittedQuality bar = some .no ∧
    state permittedQuality noted = some .yes ∧ state delayedQualityNotice noted = some .no ∧
    state delayedQualityNotice bar = some .yes ∧ state otherFeature objection = some .no ∧
    state genericQualityNotice objection = some .no ∧ state unfinishedQuality objection = some .unknown := by decide

theorem objective_deviation_needs_both_contractual_qualities_and_a_covered_feature :
    state permittedQuality specified = some .yes ∧ state inseparateQuality specified = some .no ∧
    state tacitQuality specified = some .no ∧ state inseparateQuality bar = some .yes ∧
    state contractOnly objection = some .no ∧ state contractOnly bar = some .yes ∧
    state properlyInAmendment objection = some .yes := by decide

theorem foreign_objective_documents_leave_the_actual_terms_open :
    state wrongDepartureRecord objection = some .no ∧ state wrongDepartureRecord bar = some .unknown ∧
    state wrongAmendmentDeclaration noted = some .no ∧ state wrongAmendmentDeclaration bar = some .unknown ∧
    state wrongAmendmentEvent objection = some .no ∧ state wrongAmendmentEvent bar = some .unknown ∧
    state properlyInAmendment objection = some .yes ∧ state genericQualityNotice bar = some .yes := by decide

theorem update_deviation_is_specific_to_the_objective_duty_under_475b_four :
    state permittedUpdate objection = some .yes ∧ state permittedUpdate noted = some .yes ∧
    state permittedUpdate specified = some .yes ∧ state permittedUpdate bar = some .no ∧
    state wrongDuty objection = some .no ∧ state wrongDuty bar = some .yes ∧
    state updateNotYetFound objection = some .unknown ∧ state updateNotYetFound bar = some .unknown ∧
    state durationTerm objection = some .yes ∧ state durationNotQualified objection = some .unknown ∧
    state informationTerm objection = some .yes := by decide

theorem shortening_minima_are_strict_different_and_independent_of_special_form :
    state newBelow "shorter-than-two-years-for-new-goods" = some .yes ∧
    state usedBelow "shorter-than-one-year-for-used-goods" = some .yes ∧
    state newBelow invalidShortening = some .yes ∧ state usedBelow invalidShortening = some .yes ∧
    state newBelow informed = some .yes ∧ state usedBelow informed = some .yes ∧
    state usedExact clears = some .yes ∧ state newExact clears = some .yes ∧ state newExact invalidShortening = some .no := by decide

theorem unresolved_goods_kind_matters_only_between_the_two_absolute_bounds :
    state belowUnknownGoods tooShort = some .yes ∧ state belowUnknownGoods invalidShortening = some .yes ∧
    state betweenWithUnknownGoods tooShort = some .unknown ∧ state betweenWithUnknownGoods clears = some .unknown ∧
    state aboveWithUnknownGoods tooShort = some .no ∧ state aboveWithUnknownGoods clears = some .yes := by decide

theorem the_early_contractual_deadline_is_compared_to_the_statutory_start :
    state exactCalendar tooShort = some .no ∧ state exactCalendar clears = some .yes ∧
    state earlyCalendar tooShort = some .yes ∧ state earlyCalendar clears = some .no ∧
    state startsOnOtherDate tooShort = some .unknown ∧ state startsOnOtherDate clears = some .unknown := by decide

theorem limitation_relief_must_match_the_protected_claim_and_defect :
    state usedExact protectedClaim = some .yes ∧ state claimOutside protectedClaim = some .no ∧
    state otherLimitationDefect invalidShortening = some .no ∧ state noFacilitation protectedClaim = some .no ∧
    state minimumOpen clears = some .unknown ∧ state postComplaintShortening invalidShortening = some .no := by decide

theorem special_limitation_form_requires_the_matching_notice_and_both_agreement_conditions :
    state noNotice invalidShortening = some .yes ∧ state noticeForOtherClaim informed = some .no ∧
    state noticeAfterOffer invalidShortening = some .yes ∧ state inseparateShortening invalidShortening = some .yes ∧
    state tacitShortening invalidShortening = some .yes ∧ state uncertainShorteningNotice invalidShortening = some .unknown ∧
    state shorteningSameMark clears = some .unknown ∧ state usedExact clears = some .yes := by decide

theorem damages_exception_does_not_spread_to_other_terms_or_content_control :
    state onlyDamages damagesExempt = some .yes ∧ state onlyDamages bar = some .no ∧
    state labelsOnly damagesExempt = some .no ∧ state labelsOnly bar = some .yes ∧
    state uncertainDamageQualification bar = some .unknown ∧
    state shortenedDamages invalidShortening = some .no ∧
    state agbsFail "unfair-terms-review-still-relevant-for-damages" = some .yes ∧
    state agbsFail "separately-reviewed-damages-term-fails-content-control" = some .yes ∧
    state agbsOtherClause "separately-reviewed-damages-term-fails-content-control" = some .no := by decide

theorem incompatible_damage_evidence_does_not_suppress_the_protection :
    state incompatibleDamageDesignation bar = some .yes ∧
    state incompatibleDamageDesignation damagesExempt = some .no ∧
    state incompatibleDamageDesignation "damages-evidence-incompatible-with-claim-type" = some .yes ∧
    state wrongClaimInDamagesException damagesExempt = some .no ∧
    state wrongClaimInDamagesException "damages-evidence-incompatible-with-claim-type" = some .yes ∧
    state wrongClaimInDamagesException invalidShortening = some .yes ∧ state shortenedDamages invalidShortening = some .no := by decide

theorem specific_circumvention_preserves_only_the_identified_subsection :
    state evasion "specific-circumvention-triggers-remedy-protection" = some .yes ∧ state evasion bar = some .yes ∧
    state evasionUnrelated "specific-circumvention-triggers-remedy-protection" = some .no ∧
    state evasionUnrelated bar = some .no ∧
    state circumventMinimum "specific-circumvention-triggers-limitation-protection" = some .yes ∧
    state circumventMinimum invalidShortening = some .yes ∧
    state circumventionOpen invalidShortening = some .unknown ∧ state evasiveDamages bar = some .no := by decide

private def demo (id description : String) (f : Facts) : PackageCase := {
  id := "WARE-V-" ++ id, description, findings := f.rules, asOf := some f.subject.purchase.sale.asOf,
  issues := ["Die Prüfung betrifft die konkret bezeichnete Teilwirkung der Abrede. Wirksamkeit des Kaufs, gesetzlicher Fristbeginn und Anwendbarkeit weiterer Vorschriften folgen aus der bezeichneten Fallakte. Die Wirkung einer erhobenen Verjährungseinrede ist eine eigene Frage."] }

def cases : List PackageCase := [
  demo "PRE-DEFECT-REMEDY" "Der Verkäufer hat die gesetzliche Nacherfüllung vor Mitteilung des bezeichneten Mangels zum Nachteil der Verbraucherin abbedungen." exclusion,
  demo "PRE-DEFECT-GUARANTEE" "Die konkrete nachteilige Abrede betrifft den im Katalog ausdrücklich genannten § 443." guarantee,
  demo "PRE-DEFECT-SUBTITLE" "Die Abrede beeinträchtigt eine Sonderregel der Verbraucherlieferung aus dem geschützten Untertitel." subtitle,
  demo "OUTSIDE-CATALOGUE" "Die geprüfte Klausel weicht von einer nach Abs. 1 Satz 1 nicht erfassten Vorschrift ab." unrelated,
  demo "NO-CONSUMER-DISADVANTAGE" "Ein Nachteil aus der Abweichung ist für diese konkrete Verbraucherin ausdrücklich verneint." noDisadvantage,
  demo "DISADVANTAGE-OPEN" "Die Auswirkung der Abrede auf die Verbraucherin ist noch nicht ermittelt." warinessOpen,
  demo "OTHER-CONSUMER" "Abrede wurde einer anderen Verbraucherin zugeordnet." otherConsumer,
  demo "AFTER-SAME-DEFECT-NOTICE" "Der konkret betroffene Mangel wurde dem richtigen Unternehmer vor der Abrede mitgeteilt." earlierComplaint,
  demo "AFTER-OTHER-DEFECT-NOTICE" "Dem Unternehmer wurde allein ein anderer Mangel mitgeteilt. Die Akte zum bezeichneten Mangel ist vollständig." wrongComplaint,
  demo "NOTICE-TO-OTHER-RECIPIENT" "Mitteilung wurde an eine andere Person übermittelt. Zugang beim Verkäufer ist in der vollständigen Fallakte ausgeschlossen." wronglyReceivedComplaint,
  demo "DEFECT-NOTICE-OPEN" "Ob eine einschlägige Mängelmitteilung vor der Abrede vorliegt, bleibt offen." uncertainNotice,
  demo "DEFECT-NOTICE-SAME-TICK" "Mitteilung und Abrede tragen dieselbe Zeitmarke. Ob die Mitteilung beim Abschluss bereits wirksam war, bleibt ungeklärt." sameMarkComplaint,
  demo "DEFECT-NOTICE-ALREADY-EFFECTIVE" "Zur gleichen Zeitmarke ist gesondert belegt, dass die Mitteilung beim Abschluss bereits wirksam war." establishedEarlierInSameMark,
  demo "OBJECTIVE-FEATURE-PERMITTED" "Besonderer Hinweis ging dem Verbraucherangebot voraus. Die Abweichung desselben objektiven Merkmals ist ausdrücklich und gesondert vereinbart." permittedQuality,
  demo "OBJECTIVE-ABREDE-UNMATCHED" "Der Abweichungsbefund betrifft eine andere Klausel. Für die bezeichnete Abrede bleibt der mögliche besondere Tatbestand offen." wrongDepartureRecord,
  demo "OBJECTIVE-GENERIC-INFORMATION" "Vor der Käufererklärung erfolgte eine allgemeine Beschreibung. Das abweichende Merkmal wurde nicht eigens hervorgehoben." genericQualityNotice,
  demo "OBJECTIVE-WRONG-FEATURE" "Der vorzeitige Hinweis betrifft ein anderes Gerätemerkmal." otherFeature,
  demo "OBJECTIVE-NOTICE-AFTER-OFFER" "Die Verkäuferinformation liegt nach der bindenden Verbrauchererklärung, aber vor Verkäuferannahme und Vertragsschluss." delayedQualityNotice,
  demo "OBJECTIVE-NOT-SEPARATE" "Das objektive Merkmal ist ausdrücklich, aber nicht gesondert vereinbart." inseparateQuality,
  demo "OBJECTIVE-IMPLIED-ONLY" "Die Vereinbarung ist gesondert dargestellt, aber die Zustimmung zur Abweichung wird nur konkludent angenommen." tacitQuality,
  demo "OBJECTIVE-NOTICE-UNRESOLVED" "Die Vereinbarung ist ausdrücklich und gesondert abgeschlossen. Der besondere Vorabhinweis bleibt offen." unfinishedQuality,
  demo "OBJECTIVE-OUTSIDE-SUBJECTIVE" "Die unmittelbar geschuldete konkrete Vertragsleistung ist eine subjektive Anforderung." contractOnly,
  demo "OBJECTIVE-AMENDMENT" "Die Parteien vereinbaren später vor Mitteilung des Mangels eine eigens zuvor aufgeklärte konkrete objektive Abweichung." properlyInAmendment,
  demo "OBJECTIVE-AMENDMENT-OTHER-DECLARATION" "Die eingegebene Verbrauchererklärung gehört zu einer anderen Vertragsänderung." wrongAmendmentDeclaration,
  demo "OBJECTIVE-AMENDMENT-OTHER-EVENT" "Der Abweichungsbefund enthält ein anderes Ereignis zur gleichen Zeitmarke wie die rechtlich zugeordnete Verbrauchererklärung." wrongAmendmentEvent,
  demo "OBJECTIVE-NECESSARY-UPDATE" "Bestimmt bezeichnete objektive Aktualisierungspflicht wird nach besonderem Vorabhinweis ausdrücklich und gesondert abbedungen." permittedUpdate,
  demo "OBJECTIVE-ONLY-CONTRACTUAL-UPDATE" "Die Aktualisierung ist allein vertraglich übernommen und keine objektive Pflicht aus § 475b Abs. 4." wrongDuty,
  demo "OBJECTIVE-UPDATE-FILE-OPEN" "Ob eine objektive Aktualisierungspflicht zum bezeichneten Update existiert, ist noch ungeklärt." updateNotYetFound,
  demo "OBJECTIVE-EXPECTED-UPDATE-DURATION" "Die rechtlich identifizierte gesetzliche Erwartungsdauer wird konkret und unter den besonderen Voraussetzungen geändert." durationTerm,
  demo "OBJECTIVE-EXPECTED-UPDATE-DURATION-OPEN" "Ob die genannte Dauer unter die objektiven gesetzlichen Anforderungen fällt, ist im konkreten Fall offen." durationNotQualified,
  demo "OBJECTIVE-UPDATE-INFORMATION" "Die Abrede erklärt eine bestimmte Abweichung von der gesetzlichen Update-Unterrichtung und erfüllt die beiden besonderen Vereinbarungsanforderungen." informationTerm,
  demo "USED-EXACTLY-ONE-YEAR" "Für gebrauchte Ware beträgt die vereinbarte Frist bei gültigem gesonderten Hinweis genau ein Jahr ab gesetzlichem Beginn." usedExact,
  demo "USED-LESS-THAN-ONE-YEAR" "Die Abrede für die gebrauchte Ware sieht elf Monate vor. Die besonderen Formschritte sind trotzdem einzeln erfüllt." usedBelow,
  demo "NEW-LESS-THAN-TWO-YEARS" "Bei neuer Ware unterschreiten 23 Monate den gesetzlichen Mindestzeitraum. Der besondere Vorabhinweis wurde erteilt." newBelow,
  demo "NEW-EXACTLY-TWO-YEARS" "Exakt zwei Jahre seit gesetzlichem Beginn. Der Fall setzt eine gegenüber der anderweitig anwendbaren Frist tatsächlich erleichternde Abrede voraus." newExact,
  demo "UNKNOWN-GOODS-BELOW-BOTH" "Die Wareneinordnung bleibt offen. Elf Monate unterschreiten bereits die kürzere gesetzliche Schutzgrenze." belowUnknownGoods,
  demo "UNKNOWN-GOODS-BETWEEN-MINIMA" "Die Wareneinordnung bleibt offen. 18 Monate können je nach Einordnung unter oder über dem Minimum liegen." betweenWithUnknownGoods,
  demo "UNKNOWN-GOODS-ABOVE-BOTH" "Bei 25 Monaten kann die quantitative gesetzliche Schranke unabhängig von der Wareneigenschaft geprüft werden." aboveWithUnknownGoods,
  demo "WRONG-STARTING-POINT" "Die gemessenen 24 Monate beziehen sich auf einen anderen Beginn. Die gesetzlich maßgebliche Dauer ist offen." startsOnOtherDate,
  demo "DATED-LIMITATION-EXACT" "Bei gesetzlichem Beginn am 20. Oktober folgt die Abrede exakt der danach berechneten Zweijahresgrenze." exactCalendar,
  demo "DATED-LIMITATION-EARLY" "Der gesetzliche Fristbeginn liegt einen Tag später als zugrunde gelegt. Das vereinbarte Ende verfehlt das Minimum um einen Tag." earlyCalendar,
  demo "OTHER-REMEDY" "Ein Rücktrittsrecht wird als vermeintlicher §-437-Verjährungsanspruch bezeichnet. Seine gesonderte Rechtswirkung bleibt außerhalb dieses Satzes." claimOutside,
  demo "OTHER-CLAIM-DEFECT" "Die Fristvereinbarung betrifft einen Anspruch wegen eines anderen Mangels." otherLimitationDefect,
  demo "NO-LIMITATION-RELIEF" "Die Verjährung dieses Anspruchs wird durch die Abrede rechtlich nicht erleichtert." noFacilitation,
  demo "LIMITATION-DURATION-OPEN" "Der genaue gesetzlich vergleichbare Zeitraum bleibt offen." minimumOpen,
  demo "NO-SHORTENING-NOTICE" "Eine besondere vorvertragliche Information über diese Verjährungsverkürzung fehlt nach der vollständigen Akte." noNotice,
  demo "SHORTENING-NOTICE-OPEN" "Ob ein besonderer Vorabhinweis zur Verkürzung mitgeteilt wurde, ist offen." uncertainShorteningNotice,
  demo "SHORTENING-NOTICE-OTHER-CLAIM" "Vorhandener Hinweis betrifft einen anderen Anspruch als den verkürzten." noticeForOtherClaim,
  demo "SHORTENING-NOTICE-AFTER-OFFER" "Information über die Verkürzung geht erst nach der Verbraucherklärung, aber noch vor Verkäuferannahme zu." noticeAfterOffer,
  demo "SHORTENING-NOTICE-SAME-TICK" "Vertragserklärung und besonderer Hinweis teilen eine Zeitmarke. Die rechtlich maßgebliche Reihenfolge wurde nicht geklärt." shorteningSameMark,
  demo "SHORTENING-NOT-SEPARATE" "Die Verjährungsverkürzung wurde im Vertrag ausdrücklich, aber nicht gesondert vereinbart." inseparateShortening,
  demo "SHORTENING-NOT-EXPRESS" "Die Verjährungsverkürzung ist gesondert aufgeführt. Die konkrete Vereinbarung erfolgte nach der Tatsachenakte nicht ausdrücklich." tacitShortening,
  demo "SHORTENING-AFTER-NOTICE" "Die Verkürzung wird erst nach relevanter Mängelmitteilung vereinbart. Die besondere Regel für vorzeitige Abreden greift daher nicht." postComplaintShortening,
  demo "DAMAGES-ONLY-EXCLUSION" "Der konkret betrachtete Klauselteil schließt allein Schadensersatz aus." onlyDamages,
  demo "DAMAGES-ONLY-LIMITATION" "Die gesondert als Beschränkung qualifizierte Abrede betrifft allein den konkret bezeichneten Schadensersatzanspruch." shortenedDamages,
  demo "DAMAGES-WRONG-CLAIM-LIMITATION" "Eine Beschränkung des Schadensersatzes wurde für einen anderen Anspruch als den verkürzten zugeordnet." wrongClaimInDamagesException,
  demo "DAMAGES-INCOMPATIBLE-CLAIM-TYPE" "Die geprüfte Klausel beschränkt Nacherfüllung. Eine damit unvereinbare Schadensersatzzuordnung wird als Eingabebefund ausgewiesen." incompatibleDamageDesignation,
  demo "DAMAGES-AGB-FAILURE" "Der eigene AGB-Befund beanstandet die konkrete Schadensersatzklausel trotz der Ausnahme des § 476 Abs. 3." agbsFail,
  demo "DAMAGES-OTHER-AGB-TERM" "Der AGB-Kontrollbefund betrifft eine andere Klausel." agbsOtherClause,
  demo "DAMAGES-LABEL-ONLY" "Die Bezeichnung suggeriert Schadensersatz. Geprüft wird die davon abtrennbare nachteilige Einschränkung der Nacherfüllung." labelsOnly,
  demo "DAMAGES-CHARACTER-UNCERTAIN" "Die rechtliche Qualifikation der konkret betrachteten Wirkung als Schadensersatzbeschränkung bleibt offen." uncertainDamageQualification,
  demo "CIRCUMVENTION-ORDINARY-RIGHTS" "Eine anderweitige nachteilige Gestaltung umgeht die Konkretregel des ersten Absatzes." evasion,
  demo "CIRCUMVENTION-DIFFERENT-SUBSECTION" "Die anderweitige Gestaltung ist nur dem Verjährungsschutz zugeordnet. Sie belegt keine Umgehung der geprüften Nacherfüllungsregel." evasionUnrelated,
  demo "CIRCUMVENTION-LIMITATION" "Die anderweitige Gestaltung umgeht konkret die gesetzliche Mindestverjährung und bleibt deshalb daran zu messen." circumventMinimum,
  demo "CIRCUMVENTION-OPEN" "Ob die anderweitige Gestaltung das konkret bezeichnete Mindestmaß gesetzlich umgeht, bleibt offen." circumventionOpen,
  demo "CIRCUMVENTION-AND-DAMAGES-PART" "Es gibt eine auf den ersten Absatz bezogen eingeordnete Gestaltung. Ausschließlich der rechtlich eng abgegrenzte Schadensersatzteil ist Gegenstand des vorliegenden Befunds." evasiveDamages]

end Examples

def package : Package := ⟨"consumer-purchase-terms", "Abweichende Vereinbarungen beim Verbrauchsgüterkauf nach § 476 BGB", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerPurchaseTerms
