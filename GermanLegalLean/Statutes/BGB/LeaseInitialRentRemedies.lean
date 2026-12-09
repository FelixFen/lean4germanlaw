import GermanLegalLean.Statutes.BGB.LeaseInitialRentDisclosure

namespace GermanLegalLean.BGB.LeaseInitialRentRemedies

open LeaseOperatingCosts (fact gap observed)
open LeaseInitialRentExceptions (InitialRentContext InitialRentExceptions ExceptionGround)
open LeaseInitialRentDisclosure (emit infoSource formSource TenantsContractDeclaration InformationDossier)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseNoticeEvidence (Access)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev clauseSource := "bgb.556g.1.1.adverse-departure-is-ineffective"
abbrev excessSource := "bgb.556g.1.2.rent-clause-ineffective-only-for-excess"
abbrev repaymentSource := "bgb.556g.1.3.recovery-of-overpaid-rent-as-unjust-enrichment"
abbrev knowledgeSource := "bgb.556g.1.4.section-814-is-inapplicable"
abbrev sharedIllegalitySource := "bgb.556g.1.4.section-817-sentence-2-is-inapplicable"
abbrev complaintSource := "bgb.556g.2.1.recovery-requires-complaint"
abbrev refersSource := "bgb.556g.2.2.complaint-refers-to-given-disclosure"
abbrev latenessSource := "bgb.556g.2.3.late-objection-after-thirty-months-limits-refund"
abbrev endedSource := "bgb.556g.2.3.objection-after-tenancy-ended-limits-refund"
abbrev additionalInfoSource := "bgb.556g.3.1.information-on-request-about-relevant-nonpublic-facts"
abbrev modernInfoSource := "bgb.556g.3.2.modernisation-information-explains-cost-calculation"

private def rational (x : Nat) : Rat := mkRat (Int.ofNat x) 1

structure PriceReview where
  case : InitialRentContext
  exceptions : InitialRentExceptions
  tenantsDeclaration : TenantsContractDeclaration
  information : List InformationDossier := []
  deriving Repr

def PriceReview.groundAt (v : PriceReview) (r : InitialRentContext) (g : ExceptionGround) : Guard :=
  let dossiers := v.information.filter (fun d => d.lease == r.key && d.ground == g)
  let relying := match dossiers with
    | [] => gap infoSource "Geprüfte Auskunft und Nachholung zum geltend gemachten Ausnahmetatbestand"
    | [d] => d.mayRely r v.exceptions v.tenantsDeclaration g
    | _ => fact infoSource "Für denselben Ausnahmetatbestand liegen mehrere nicht zusammengeführte Auskunftsakten vor" .disputed
  .all [v.exceptions.material r g,relying]

inductive ApplicableCeiling where
  | limited (monthlyCents : Rat)
  | excludedBy (support : List ExceptionGround)
  deriving Repr

def PriceReview.ceilingAt (v : PriceReview) (atTime : Tick) : Option ApplicableCeiling := do
  let r := {v.case with reviewedAt := atTime}
  if !(r.regulated excessSource).established then none else
    let exclusions := [ExceptionGround.newUnit,ExceptionGround.comprehensiveModernisation]
    let configured := v.groundAt r
    match exclusions.filter (fun g => (configured g).established) with
    | found@(_ :: _) => some (.excludedBy found)
    | [] => do
      if !(exclusions.all (fun g => (configured g).established false)) then none else do
        let ordinary ← r.standardCap
        let increments := [ExceptionGround.formerRent,ExceptionGround.recentModernisation]
        let values ← increments.mapM fun g =>
          let evaluated := configured g
          if evaluated.established then v.exceptions.exceptionalCap r g
          else if evaluated.established false then some ordinary else none
        return .limited (values.foldl (fun highest candidate => if highest < candidate then candidate else highest) ordinary)

def PriceReview.monthlyExcess (v : PriceReview) : Option Rat := do
  let promised ← v.case.rent.initialRentMonthlyCents.value?
  if v.case.standardCap.any (rational promised ≤ ·) then some 0 else do
    let limit ← v.ceilingAt v.case.reviewedAt
    match limit with
    | .excludedBy _ => some 0
    | .limited bound => some (if rational promised > bound then rational promised - bound else 0)

def PriceReview.findings (v : PriceReview) : List (Branch String) :=
  let subject := v.case.subject
  let result := v.monthlyExcess
  let quantified := match result with
    | some amount => .check "Die vereinbarte Anfangsmiete überschreitet die maßgebliche Grenze" (0 < amount)
    | none => gap excessSource "Vereinbarte Miete und abschließend bestimmbare Preisgrenze für die konkret belegten Ausnahmen"
  [emit "initial-rent-clause-is-ineffective-only-to-the-excess" [excessSource,clauseSource] subject
      (match result with
       | some amount => s!"Die Anfangsmietvereinbarung ist nach § 556g Abs. 1 Satz 2 im Umfang des Überschusses von {amount} Cent unwirksam."
       | none => "Unwirksamkeit und Höhe eines Überschusses der Anfangsmietvereinbarung sind im konkreten Umfang offen.")
      (.all [v.case.regulated excessSource,quantified]) (some v.case.reviewedAt)]

structure NonPriceRentTerm where
  lease : LeaseRef
  id : String
  reviewedAt : Tick
  establishedAgreement : Evidence := .unknown
  doesNotSetTheInitialRent : Evidence := .unknown
  legallyDepartsFromSubchapterToTheTenantsDisadvantage : Evidence := .unknown
  deriving Repr

def NonPriceRentTerm.ineffectiveness (e : NonPriceRentTerm) (r : InitialRentContext) : Branch String :=
  let src := clauseSource
  let applies := if e.lease != r.key || e.id.isEmpty || e.reviewedAt != r.reviewedAt then
    gap src "Wirksamkeitsprüfung der bezeichneten sonstigen Klausel dieses Mietverhältnisses"
  else .all [r.housing src,fact src "Vereinbarte Klausel dieses Mietverhältnisses ist festgestellt" e.establishedAgreement,
    fact src "Die Klausel regelt keine anfängliche Miethöhe, für die Satz 2 maßgeblich wäre" e.doesNotSetTheInitialRent,
    fact src "Die Klausel weicht von den Vorschriften dieses Unterkapitels zum Nachteil des Mieters ab"
      e.legallyDepartsFromSubchapterToTheTenantsDisadvantage]
  emit "other-tenant-adverse-agreement-is-ineffective" [src] (r.subject ++ " · " ++ e.id)
    "Die nachteilige Abweichung von diesem Unterkapitel ist nach § 556g Abs. 1 Satz 1 unwirksam." applies (some r.reviewedAt)

inductive PreviousInformationForComplaint where
  | explicitlyAbsent (examinedAllQualifyingDisclosures : Evidence)
  | identified (disclosureIds : List String) (allRelevantDisclosuresLegallyIdentified : Evidence)
  | unknown | disputed
  deriving Repr

structure RentComplaint where
  lease : LeaseRef
  id : String
  tenant : String
  landlord : String
  access : Option Access := none
  form : Form.DeclarationFacts
  legallyObjectsToThisBreach : Evidence := .unknown
  priorInformation : PreviousInformationForComplaint := .unknown
  referencesDisclosures : List String := []
  legallyAddressesDisclosedFacts : Evidence := .unknown
  deriving Repr

def RentComplaint.receipt (c : RentComplaint) (r : InitialRentContext) : Guard × Option Tick :=
  Access.recorded c.access c.id c.landlord r.reviewedAt complaintSource

def RentComplaint.addressesInformation (c : RentComplaint) : Guard :=
  match c.priorInformation with
  | .explicitlyAbsent e => fact refersSource "Für dieses Mietverhältnis ist keine beachtliche Vorabauskunft festgestellt und die Akte ist vollständig" e
  | .identified ids complete => .all [fact refersSource "Alle für die konkrete Rüge einschlägigen Auskünfte sind rechtlich festgestellt" complete,
      .check "Die Rüge bezieht sich auf die bezeichneten Auskünfte" (!ids.isEmpty && ids.all (c.referencesDisclosures.contains ·)),
      fact refersSource "Die Rüge nimmt in der gesetzlich erforderlichen Weise auf diese Auskünfte Bezug" c.legallyAddressesDisclosedFacts]
  | .unknown => gap refersSource "Anwendbare Vorabauskunft und erforderlicher Bezug der Rüge"
  | .disputed => fact refersSource "Rechtlich einschlägige Vorabauskunft ist streitig" .disputed

def RentComplaint.established (c : RentComplaint) (r : InitialRentContext) : Guard :=
  let src := complaintSource
  if c.lease != r.key || c.id.isEmpty || c.tenant != r.key.tenant || c.landlord != r.key.landlord then
    gap src "Rüge dieses Mieters gegenüber diesem Vermieter zu genau diesem Vertrag"
  else .all [r.housing src,(c.receipt r).1,
    fact src "Der Mieter rügt den konkret einschlägigen Verstoß gegen die Anfangsmietvorschriften" c.legallyObjectsToThisBreach,
    Form.textForm {declarations := .single c.form},c.addressesInformation]

def PriceReview.confirmedDisclosureIdsAt (v : PriceReview) (receipt : Tick) : List String :=
  let r := {v.case with reviewedAt := receipt}
  (v.information.filterMap fun dossier => do
    let original ← dossier.prior
    if dossier.lease != r.key then none
    else if (original.priorSubstance r v.exceptions v.tenantsDeclaration dossier.ground).established &&
        original.requiredForm.established then some original.id
    else none).eraseDups

def RentComplaint.reconciled (c : RentComplaint) (v : PriceReview) : Guard :=
  let compared := match (c.receipt v.case).2 with
  | some time =>
    let proved := v.confirmedDisclosureIdsAt time
    let contradiction := match c.priorInformation with
      | .explicitlyAbsent .yes => !proved.isEmpty
      | .identified complete .yes => proved.any (fun key => !complete.contains key)
      | _ => false
    if contradiction then
      fact refersSource "Die Rügeakte verneint eine bis zum Rügezugang dokumentierte einschlägige Vermieterauskunft" .disputed
    else .top
  | none => gap refersSource "Bis zum Rügezugang erteilte, für dieses Mietverhältnis festgestellte Vermieterauskünfte"
  .all [c.established v.case,compared]

inductive EndAtComplaint where
  | existing (tenancyStillExistsAtReceipt : Evidence)
  | ended (termination : Occurrence) (legallyEndsThisTenancy : Evidence)
  | unknown | disputed
  deriving Repr

structure ComplaintTemporalReview where
  lease : LeaseRef
  complaint : String
  effectiveStartOfTenancy : Tick
  firstReceiptMoreThanThirtyMonthsAfterStart : Datum Tick := .unknown
  thirtyMonthCutoffLegallyDetermined : Evidence := .unknown
  endAtReceipt : EndAtComplaint := .unknown
  deriving Repr

def EndAtComplaint.reconciled (input : EndAtComplaint) (r : InitialRentContext) (receipt : Tick) : Guard :=
  let period := r.residence.lease.period
  let disputed := fact endedSource "Mietzeitraum und Rügeakte enthalten widersprüchliche Belege zum Ende desselben Mietverhältnisses" .disputed
  let unknown := gap endedSource "Bestand des Mietverhältnisses beim Zugang der Rüge"
  let (reported,reportedEnd) : Guard × Option Tick := match input with
    | .existing .yes => (.check "Mietverhältnis besteht beim Zugang der Rüge noch" false,none)
    | .ended t confirms =>
      let termination := Guard.all [observed t r.reviewedAt endedSource "Beendigung des bezeichneten Mietverhältnisses",
        fact endedSource "Der Vorgang ist der rechtlich erhebliche Beendigungstatbestand dieses Mietverhältnisses" confirms]
      if termination.established then
        (.all [termination,.check "Mietverhältnis war beim Zugang der Rüge bereits beendet" (t.atTime ≤ receipt)],some t.atTime)
      else if t.established == .disputed || confirms == .disputed then (disputed,none)
      else (unknown,none)
    | .disputed | .existing .disputed => (disputed,none)
    | _ => (unknown,none)
  if period.legallyCoversThisExtent == .disputed || reported.gaps.any (·.evidence == .disputed) then disputed
  else if period.legallyCoversThisExtent != .yes then reported
  else if period.endsBefore.any (· ≤ period.beginsAt) ||
      (period.endsBefore.isSome && reportedEnd.isSome && period.endsBefore != reportedEnd) then disputed
  else if period.endsBefore.any (· ≤ receipt) then
    if reported.established false then disputed
    else .check "Rechtlich zugeordneter Mietzeitraum war bei Rügezugang bereits beendet" true
  else if (period.contains receipt endedSource "Rechtlich bestätigter Mietzeitraum").established then
    if reportedEnd.any (· ≤ period.observedThrough) && period.endsBefore.isNone then disputed
    else .check "Der rechtlich bestätigte Mietzeitraum besteht am Tag des Rügezugangs fort" false
  else reported

def ComplaintTemporalReview.routes (d : ComplaintTemporalReview) (c : RentComplaint) (r : InitialRentContext) : Guard × Guard :=
  if d.lease != r.key || d.complaint != c.id || d.effectiveStartOfTenancy != r.newTenancyBegins.atTime then
    (gap latenessSource "Dreißig-Monats-Frist und Beginn des konkreten Mietverhältnisses",
     gap endedSource "Beendigung genau dieses Mietverhältnisses im Zeitpunkt der konkreten Rüge")
  else match (c.receipt r).2 with
    | none => (gap latenessSource "Rechtlich maßgeblicher Zugang der Rüge nach dem Mietbeginn",
        gap endedSource "Rechtlich maßgeblicher Zugang der Rüge und Ende des Mietverhältnisses")
    | some time =>
      let late := Guard.all [r.starts latenessSource,
        fact latenessSource "Erste nach Ablauf von dreißig Monaten liegende Zeitmarke ist für diesen Mietbeginn ermittelt"
          d.thirtyMonthCutoffLegallyDetermined,
        if d.thirtyMonthCutoffLegallyDetermined == .yes then
          d.firstReceiptMoreThanThirtyMonthsAfterStart.checked "Rechtlich bestimmte zeitliche Grenze für die Rüge" [latenessSource] fun cutoff =>
            if cutoff ≤ d.effectiveStartOfTenancy then
              fact latenessSource "Dreißig-Monats-Grenze liegt widersprüchlich spätestens beim Mietbeginn" .disputed
            else .check "Rüge ist mehr als dreißig Monate nach Mietbeginn zugegangen" (cutoff ≤ time)
        else gap latenessSource "Beleg der kalendarischen Grenze"]
      (late,d.endAtReceipt.reconciled r time)

def complaintFindings (c : RentComplaint) (d : ComplaintTemporalReview) (v : PriceReview) : List (Branch String) :=
  let r := v.case
  let (late,ended) := d.routes c r
  let subject := r.subject ++ " · " ++ c.id
  let time := (c.receipt r).2
  [emit "established-tenants-complaint-permits-refund-review" [complaintSource,refersSource,formSource] subject
      "Die erforderliche Rüge ist rechtlich festgestellt; tatsächlich rückforderbare Zahlungen werden gesondert geprüft."
      (c.reconciled v) time,
   emit "late-complaint-limits-recovery-to-rent-falling-due-after-receipt" [latenessSource,complaintSource] subject
      "Bei mehr als dreißig Monaten bis zur Rüge sind nur die nach Zugang der Rüge fällig gewordenen Zahlungen rückforderbar."
      (.all [c.reconciled v,late]) time,
   emit "already-ended-tenancy-limits-recovery-to-rent-falling-due-after-receipt" [endedSource,complaintSource] subject
      "Bei vor oder mit Zugang der Rüge bereits beendetem Mietverhältnis besteht die Rückforderung im Rahmen des § 556g Abs. 2 nur für danach fällig gewordene Miete."
      (.all [c.reconciled v,ended]) time]

structure PeriodicRentPayment where
  lease : LeaseRef
  id : String
  tenant : String
  landlord : String
  paid : Occurrence
  legallyDueAt : Tick
  sumCents : Datum Nat := .unknown
  legallyPaidOnThisAgreedInitialRent : Evidence := .unknown
  legalDueDateAndTemporalRentBasisEstablished : Evidence := .unknown
  dueAfterComplaintAtCommonTime : Evidence := .unknown
  otherUnjustEnrichmentRequirementsCleared : Evidence := .unknown
  deriving Repr

def PeriodicRentPayment.excess (p : PeriodicRentPayment) (v : PriceReview) : Option Rat := do
  let requested ← v.case.rent.initialRentMonthlyCents.value?
  let paid ← p.sumCents.value?
  if p.legalDueDateAndTemporalRentBasisEstablished != .yes || p.legallyDueAt > v.case.reviewedAt then none else
    let received := rational (min requested paid)
    let atDue := {v.case with reviewedAt := p.legallyDueAt}
    if atDue.standardCap.any (received ≤ ·) then some 0 else do
      match ← v.ceilingAt p.legallyDueAt with
      | .excludedBy _ => some 0
      | .limited permitted =>
        let deduced := received - permitted
        return if deduced > 0 then deduced else 0

def PeriodicRentPayment.recovery (p : PeriodicRentPayment) (v : PriceReview) (c : RentComplaint)
    (d : ComplaintTemporalReview) : Guard :=
  let src := repaymentSource
  let r := v.case
  if p.lease != r.key || p.id.isEmpty || p.tenant != r.key.tenant || p.landlord != r.key.landlord then
    gap src "Nachgewiesene Mietzahlung dieses Mieters an diesen Vermieter im konkret bestimmten Zeitabschnitt"
  else
    let (late,ended) := d.routes c r
    let limitation := Guard.any [late,ended]
    let afterComplaint := match (c.receipt r).2 with
      | some atTime => AssignmentDebtorProtection.precedes atTime p.legallyDueAt p.dueAfterComplaintAtCommonTime
          "Miete ist nach Zugang der Rüge fällig geworden" latenessSource
      | none => gap latenessSource "Zugang der Rüge vor Fälligkeit dieses Mietzahlungsteils"
    let amount := match p.excess v with
      | some paid => Guard.check "Der rechtlich nach § 556d oder § 556e nicht geschuldete geleistete Betrag ist positiv" (paid > 0)
      | none => gap src "Zugeordneter Mietbetrag und zum Zeitbezug der Mietzahlung rechtlich verfügbare Ausnahmen"
    .all [r.regulated src,c.reconciled v,observed p.paid r.reviewedAt src "Konkrete Mietzahlung tatsächlich geleistet",
      fact src "Mieter hat den Geldbetrag auf die bezeichnete anfängliche Mietvereinbarung geleistet" p.legallyPaidOnThisAgreedInitialRent,
      fact src "Fälligkeit und zeitlich einschlägiger rechtlicher Bewertungsbezug sind gerade für diese Zahlung festgestellt"
        p.legalDueDateAndTemporalRentBasisEstablished,
      fact src "Die übrigen für diesen Rückzahlungsanspruch maßgeblichen Bereicherungsvoraussetzungen greifen"
        p.otherUnjustEnrichmentRequirementsCleared,
      .any [.deny limitation,afterComplaint],amount]

def PeriodicRentPayment.findings (p : PeriodicRentPayment) (v : PriceReview) (c : RentComplaint)
    (d : ComplaintTemporalReview) : List (Branch String) :=
  let subject := v.case.subject ++ " · " ++ p.id
  let guard := p.recovery v c d
  let time := some v.case.reviewedAt
  let relevant := if p.lease != v.case.key || p.tenant != v.case.key.tenant || p.landlord != v.case.key.landlord then
    gap repaymentSource "Abgrenzung des geltend gemachten Bereicherungsanspruchs in diesem Mietverhältnis"
  else .all [v.case.regulated repaymentSource,
    observed p.paid v.case.reviewedAt repaymentSource "Mietzahlung im Rahmen des bezeichneten Anfangsmietverhältnisses",
    fact repaymentSource "Geltend gemachter Zahlungsbestandteil ist der geprüften Anfangsmiete zugeordnet"
      p.legallyPaidOnThisAgreedInitialRent,
    match p.excess v with
    | some result => .check "Der konkret geprüfte Anspruch betrifft aufgrund der Anfangsmietgrenze zu viel gezahlte Miete" (result > 0)
    | none => gap repaymentSource "Rückforderungszuordnung zu einer wegen der einschlägigen Grenzen überhöhten Miete"]
  [emit "landlord-owes-refund-of-the-recoverable-unlawful-payment" [repaymentSource,complaintSource,refersSource,latenessSource,endedSource] subject
      (match p.excess v with
       | some amount => s!"Für diese Zahlung sind {amount} Cent überhöhte Miete bereicherungsrechtlich herauszugeben."
       | none => "Der Umfang einer Rückzahlung überhöhter Miete ist offen.") guard time,
   emit "knowledge-of-non-debt-defense-does-not-apply" [knowledgeSource,repaymentSource] subject
      "§ 814 ist auf den bereicherungsrechtlichen Rückzahlungsanspruch nach § 556g Abs. 1 Satz 3 nicht anzuwenden."
      relevant time,
   emit "shared-illegal-purpose-defense-does-not-apply" [sharedIllegalitySource,repaymentSource] subject
      "§ 817 Satz 2 ist auf den bereicherungsrechtlichen Rückzahlungsanspruch nach § 556g Abs. 1 Satz 3 nicht anzuwenden."
      relevant time]

inductive InquiryKind where
  | standardFact | modernisationCosts
  deriving Repr, BEq

structure RentInformationInquiry where
  lease : LeaseRef
  id : String
  tenant : String
  landlord : String
  intendedFact : String
  kind : InquiryKind
  document : Form.DeclarationFacts
  access : Option Access := none
  factMaterialToTheLegalityOfThisInitialRent : Evidence := .unknown
  factGenerallyAccessible : Evidence := .unknown
  landlordCanSupplyWithoutDifficulty : Evidence := .unknown
  deriving Repr

def RentInformationInquiry.bound (q : RentInformationInquiry) (r : InitialRentContext) : Guard :=
  let src := additionalInfoSource
  if q.lease != r.key || q.id.isEmpty || q.intendedFact.isEmpty || q.tenant != r.key.tenant || q.landlord != r.key.landlord then
    gap src "Rechtlich bestimmtes Auskunftsverlangen dieses Mieters gegenüber diesem Vermieter zur bezeichneten Tatsache"
  else .all [r.housing src, (Access.recorded q.access q.id q.landlord r.reviewedAt src).1,
    Form.textForm {declarations := .single q.document},
    fact src "Die bezeichnete Tatsache ist für die Zulässigkeit der konkret vereinbarten Anfangsmiete maßgeblich"
      q.factMaterialToTheLegalityOfThisInitialRent,
    .deny (fact src "Die Tatsache ist allgemein zugänglich" q.factGenerallyAccessible),
    fact src "Der Vermieter kann über genau diese Tatsache unschwer Auskunft erteilen" q.landlordCanSupplyWithoutDifficulty]

structure ModernisationAnswer where
  lease : LeaseRef
  inquiry : String
  id : String
  landlord : String
  tenant : String
  document : Form.DeclarationFacts
  access : Option Access := none
  givesCalculationFromActualCosts : Evidence := .unknown
  outlinesSections559And559a : Evidence := .unknown
  satisfiesCorresponding555cParagraphThreeRequirements : Evidence := .unknown
  deriving Repr

def ModernisationAnswer.qualifies (s : ModernisationAnswer) (q : RentInformationInquiry) (r : InitialRentContext) : Guard :=
  let src := modernInfoSource
  if s.lease != r.key || s.inquiry != q.id || s.id.isEmpty || s.landlord != r.key.landlord || s.tenant != r.key.tenant then
    gap src "Auskunft zu genau der nachgefragten Modernisierungsmaßnahme zwischen denselben Beteiligten"
  else .all [q.bound r,.check "Auskunft betrifft die konkret erfassten Modernisierungskosten" (q.kind == .modernisationCosts),
    Form.textForm {declarations := .single s.document},(Access.recorded s.access s.id s.tenant r.reviewedAt src).1,
    fact src "Die Erhöhung wird auf Grundlage der tatsächlich entstandenen Kosten berechnet" s.givesCalculationFromActualCosts,
    fact src "Die Voraussetzungen der §§ 559 und 559a sind entsprechend erläutert" s.outlinesSections559And559a,
    fact src "Die Anforderungen des § 555c Abs. 3 werden bei den Modernisierungsangaben entsprechend erfüllt"
      s.satisfiesCorresponding555cParagraphThreeRequirements]

def inquiryFindings (q : RentInformationInquiry) (answer : Option ModernisationAnswer) (r : InitialRentContext) : List (Branch String) :=
  let subject := r.subject ++ " · " ++ q.intendedFact
  let time := some r.reviewedAt
  let ordinary := q.bound r
  let modernisation := Guard.all [ordinary,.check "Anfrage betrifft Auskunft über Modernisierungsmaßnahmen nach § 556e Abs. 2"
    (q.kind == .modernisationCosts)]
  [emit "landlord-must-provide-the-requested-nonpublic-information" [additionalInfoSource,formSource] subject
      "Der Vermieter ist zur Auskunft über die konkret erfragte maßgebliche Tatsache verpflichtet." ordinary time,
   emit "modernisation-information-must-explain-costs-and-legal-basis" [modernInfoSource,additionalInfoSource,formSource] subject
      "Die Angaben zur Modernisierung müssen die entsprechende Kostenberechnung, Erläuterungen und Angaben nach § 559b Abs. 1 Sätze 2 und 3 enthalten."
      modernisation time,
   emit "modernisation-answer-meets-the-specific-requirements" [modernInfoSource,additionalInfoSource,formSource] subject
      "Die nachgefragten Modernisierungsangaben erfüllen die hier konkret geprüften zusätzlichen Informationsanforderungen."
      (.all [modernisation,match answer with | some e => e.qualifies q r | none => gap modernInfoSource "Zugeordnete Modernisierungsauskunft des Vermieters"])
      time]

namespace Examples

open LeaseInitialRentDisclosure
open LeaseInitialRentExceptions.Examples (day instant witnessed key context prior works fresh comprehensive begins)

private def atDate (date : Deadlines.Date) : InitialRentContext :=
  {context with
    reviewedAt := instant date
    residence := {context.residence with lease := {context.residence.lease with asOf := max (instant date) context.residence.lease.asOf}} }

private def tenantAct : TenantsContractDeclaration :=
  ⟨key,key.tenant,witnessed "Mieterin gibt die Vertragserklärung ab" (day 2027 3 19),.yes⟩

private def completeForm : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }

private def accepted (id recipient : String) (date : Deadlines.Date) : Access :=
  .assessed ⟨id,recipient,Stamp.known (instant date),.yes⟩

private def information (g : ExceptionGround) (date : Deadlines.Date) (properForm : Bool := true)
    (label : String := "Vorvertragliche Auskunft V7") : ExceptionInformation :=
  ⟨key,g,label,key.landlord,key.tenant,some (accepted label key.tenant date),.found date,
    if properForm then completeForm else {completeForm with readable := .no},.yes,.yes,
    if g == .formerRent then .found 102000 else .unknown,.unknown⟩

private def priorProper := information .formerRent (day 2027 3 15)
private def priorOral := information .formerRent (day 2027 3 15) false
private def cure := information .formerRent (day 2027 4 10) true "Nachgeholte Auskunft N8"
private def letter (g : ExceptionGround) := information g (day 2027 3 15)
private def relevant : InitialRentExceptions := ⟨some prior,some works,some fresh,some comprehensive,.yes⟩
private def onlyFormer : InitialRentExceptions := ⟨some prior,none,none,none,.yes⟩
private def noExceptions : InitialRentExceptions := ⟨none,none,none,none,.yes⟩
private def properPrior : InformationDossier := ⟨key,.formerRent,some priorProper,none,.yes,.yes⟩
private def omittedAndCured : InformationDossier := ⟨key,.formerRent,none,some cure,.yes,.yes⟩
private def omittedAndNotCured : InformationDossier := ⟨key,.formerRent,none,none,.yes,.yes⟩
private def formOnlyAndCured : InformationDossier := ⟨key,.formerRent,some priorOral,some cure,.yes,.yes⟩
private def formOnlyAndNotCured : InformationDossier := ⟨key,.formerRent,some priorOral,none,.yes,.yes⟩

private def ordinaryPrice (r : InitialRentContext) : PriceReview := ⟨r,noExceptions,tenantAct,[]⟩
private def withFormer (r : InitialRentContext) (d : InformationDossier) : PriceReview := ⟨r,onlyFormer,tenantAct,[d]⟩
private def contextAfterTwoYears := atDate (day 2029 4 11)
private def contextLastBarDay := atDate (day 2029 4 10)
private def lateContext := atDate (day 2029 11 15)

private def complaintAt (date : Deadlines.Date) : RentComplaint :=
  ⟨key,"Rüge der Anfangsmietgrenze R16",key.tenant,key.landlord,
    some (accepted "Rüge der Anfangsmietgrenze R16" key.landlord date),completeForm,.yes,.explicitlyAbsent .yes,[],.unknown⟩
private def earlyComplaint := complaintAt (day 2027 6 1)
private def complaintWithReference : RentComplaint := {earlyComplaint with
  priorInformation := .identified [priorProper.id] .yes
  referencesDisclosures := [priorProper.id]
  legallyAddressesDisclosedFacts := .yes}
private def lateComplaint := complaintAt (day 2029 10 2)
private def exactThirtyMonths := complaintAt (day 2029 10 1)
private def complaintHorizon (c : RentComplaint) : ComplaintTemporalReview :=
  ⟨key,c.id,instant begins,.found (instant (day 2029 10 2)),.yes,.existing .yes⟩
private def afterTermination : ComplaintTemporalReview :=
  {complaintHorizon earlyComplaint with
    endAtReceipt := .ended (witnessed "Mietverhältnis war vor dem Zugang der Rüge beendet" (day 2027 5 31)) .yes}
private def terminatedContext : InitialRentContext := {lateContext with
  residence := {lateContext.residence with lease := {lateContext.residence.lease with
    period := {lateContext.residence.lease.period with endsBefore := some (instant (day 2027 5 31))}}}}
private def unclearEnd : InitialRentContext := {lateContext with
  residence := {lateContext.residence with lease := {lateContext.residence.lease with
    period := {lateContext.residence.lease.period with observedThrough := instant (day 2027 5 31)}}}}

private def paymentOn (due paid : Deadlines.Date) : PeriodicRentPayment :=
  ⟨key,"Bezahlte Miete für den konkreten Monat",key.tenant,key.landlord,witnessed "Mietzahlung nachweislich geleistet" paid,
    instant due,.found 110000,.yes,.yes,.unknown,.yes⟩
private def oldRent := paymentOn (day 2027 5 3) (day 2027 5 4)
private def newRent := paymentOn (day 2029 11 2) (day 2029 11 3)

private def infoInquiry : RentInformationInquiry :=
  ⟨key,"Auskunftsverlangen I4",key.tenant,key.landlord,"Tatsächliche Kosten der Modernisierung V8",.modernisationCosts,
    completeForm,some (accepted "Auskunftsverlangen I4" key.landlord (day 2027 5 11)),.yes,.no,.yes⟩
private def detailedAnswer : ModernisationAnswer :=
  ⟨key,infoInquiry.id,"Modernisierungsauskunft A4",key.landlord,key.tenant,completeForm,
    some (accepted "Modernisierungsauskunft A4" key.tenant (day 2027 5 15)),.yes,.yes,.yes⟩
private def adverseTerm : NonPriceRentTerm :=
  ⟨key,"Vorabverzicht auf gesetzliche Auskunft",context.reviewedAt,.yes,.yes,.yes⟩

private def supports (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556g-" ++ id)).map (·.supported)).getD false
private def refutes (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556g-" ++ id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == "556g-" ++ id)).isSome && !supports branches id && !refutes branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

theorem allFourDisclosuresAreIdentifiedAndNeedTimelyMatchingAdequateContent :
    let priorWrongAmount : InformationDossier := {properPrior with prior := some {priorProper with disclosedPriorRentCents := .found 101999}}
    let late : InformationDossier := {properPrior with prior := some (information .formerRent (day 2027 3 20))}
    let provided := "prior-information-in-text-form-fits-the-exception"
    let permitted := fun g => (⟨key,g,some (letter g),none,.yes,.yes⟩ : InformationDossier)
    ExceptionGround.all.all (fun g =>
      supports (disclosureFindings (permitted g) context relevant tenantAct g) provided) = true ∧
    refutes (disclosureFindings priorWrongAmount context relevant tenantAct .formerRent) provided = true ∧
    refutes (disclosureFindings late context relevant tenantAct .formerRent) provided = true := by decide

theorem omissionWaitsTwoYearsWhileFormOnlyDefectMayBeCuredImmediately :
    let relied := fun (d : InformationDossier) (r : InitialRentContext) => d.mayRely r onlyFormer tenantAct .formerRent
    let unknown : InformationDossier := {omittedAndNotCured with examinedAllPriorOpportunitiesAndDisclosures := .unknown}
    (relied omittedAndNotCured context).established false = true ∧
    (relied omittedAndCured context).established false = true ∧
    (relied omittedAndCured contextLastBarDay).established false = true ∧
    (relied omittedAndCured contextAfterTwoYears).established = true ∧
    (relied formOnlyAndCured context).established = true ∧
    (relied formOnlyAndNotCured context).established false = true ∧
    (relied unknown context).established = false ∧ (relied unknown context).established false = false := by decide

theorem priceClauseKeepsItsLawfulPartAndRespectsEachProvenException :
    let bothNarrowGrounds : InitialRentExceptions := {onlyFormer with recentWorks := some works}
    let additional : InformationDossier := ⟨key,.recentModernisation,some (letter .recentModernisation),none,.yes,.yes⟩
    let bothCaps : PriceReview := ⟨context,bothNarrowGrounds,tenantAct,[properPrior,additional]⟩
    let fullExemption : PriceReview :=
      ⟨context,{noExceptions with newUnit := some fresh,firstAfterWorks := some comprehensive},tenantAct,
        [⟨key,.newUnit,some (letter .newUnit),none,.yes,.yes⟩,
         ⟨key,.comprehensiveModernisation,some (letter .comprehensiveModernisation),none,.yes,.yes⟩]⟩
    let agreedAtOrdinaryLimit : InitialRentContext :=
      {context with rent := {context.rent with initialRentMonthlyCents := .found 99000}}
    let unresolvedExceptions : PriceReview := ⟨agreedAtOrdinaryLimit,{},tenantAct,[]⟩
    (ordinaryPrice context).monthlyExcess = some 11000 ∧
    (withFormer context properPrior).monthlyExcess = some 8000 ∧
    (withFormer context omittedAndNotCured).monthlyExcess = some 11000 ∧
    bothCaps.monthlyExcess = some 4000 ∧ fullExemption.monthlyExcess = some 0 ∧
    ((fullExemption.ceilingAt context.reviewedAt).map fun limit => match limit with
      | .excludedBy grounds => grounds.length
      | .limited _ => 0) = some 2 ∧
    unresolvedExceptions.monthlyExcess = some 0 ∧
    (adverseTerm.ineffectiveness context).supported = true := by decide

theorem recoverySeparatesComplaintDateTerminationAndTheActualDueDate :
    let old := "landlord-owes-refund-of-the-recoverable-unlawful-payment"
    let v := ordinaryPrice lateContext
    let wrongInfo : RentComplaint := {earlyComplaint with priorInformation := .identified [priorProper.id] .yes}
    let linkedInfo : RentComplaint := { wrongInfo with referencesDisclosures := [priorProper.id],legallyAddressesDisclosedFacts := .yes }
    let actualReceiptAfterLongTime := newRent.findings v lateComplaint (complaintHorizon lateComplaint)
    let correctedAfterPayment := withFormer contextAfterTwoYears omittedAndCured
    oldRent.excess v = some 11000 ∧ supports (oldRent.findings v earlyComplaint (complaintHorizon earlyComplaint)) old = true ∧
    refutes (oldRent.findings v lateComplaint (complaintHorizon lateComplaint)) old = true ∧
    supports (oldRent.findings v exactThirtyMonths (complaintHorizon exactThirtyMonths)) old = true ∧
    refutes (oldRent.findings (ordinaryPrice terminatedContext) earlyComplaint afterTermination) old = true ∧
    supports actualReceiptAfterLongTime old = true ∧
    supports actualReceiptAfterLongTime "knowledge-of-non-debt-defense-does-not-apply" = true ∧
    supports actualReceiptAfterLongTime "shared-illegal-purpose-defense-does-not-apply" = true ∧
    correctedAfterPayment.monthlyExcess = some 8000 ∧ oldRent.excess correctedAfterPayment = some 11000 ∧
    (wrongInfo.established lateContext).established false = true ∧ (linkedInfo.established lateContext).established = true := by decide

theorem conflictingDisclosuresAndEndOfLeaseRemainOpenForPreviousRent :
    let priorWasGiven := withFormer lateContext properPrior
    let previous := oldRent.recovery priorWasGiven earlyComplaint (complaintHorizon earlyComplaint)
    let ceased := oldRent.recovery (ordinaryPrice terminatedContext) earlyComplaint (complaintHorizon earlyComplaint)
    let conjecturedEnd : ComplaintTemporalReview := {complaintHorizon earlyComplaint with
      endAtReceipt := .ended ⟨"Behauptetes, nicht nachgewiesenes Ende",instant (day 2027 5 31),.no⟩ .yes}
    let unresolvedEnd := oldRent.recovery (ordinaryPrice unclearEnd) earlyComplaint conjecturedEnd
    previous.established = false ∧ previous.established false = false ∧ previous.gaps.any (·.evidence == .disputed) = true ∧
    ceased.established = false ∧ ceased.established false = false ∧ ceased.gaps.any (·.evidence == .disputed) = true ∧
    unresolvedEnd.established = false ∧ unresolvedEnd.established false = false ∧
    (oldRent.recovery priorWasGiven complaintWithReference (complaintHorizon complaintWithReference)).established = true ∧
    (oldRent.recovery (ordinaryPrice terminatedContext) earlyComplaint afterTermination).established false = true := by decide

theorem informationRequestNeedsPrivateRelevantFactsAndModernisationAnswerNeedsCalculations :
    let publicFact : RentInformationInquiry := {infoInquiry with factGenerallyAccessible := .yes}
    let nonMaterial : RentInformationInquiry := {infoInquiry with factMaterialToTheLegalityOfThisInitialRent := .no}
    let hardToProvide : RentInformationInquiry := {infoInquiry with landlordCanSupplyWithoutDifficulty := .no}
    let incomplete : ModernisationAnswer := {detailedAnswer with givesCalculationFromActualCosts := .no}
    let oral : RentInformationInquiry := {infoInquiry with document := {completeForm with readable := .no}}
    (infoInquiry.bound context).established = true ∧ (publicFact.bound context).established false = true ∧
    (nonMaterial.bound context).established false = true ∧ (hardToProvide.bound context).established false = true ∧
    (detailedAnswer.qualifies infoInquiry context).established = true ∧
    (incomplete.qualifies infoInquiry context).established false = true ∧
    (oral.bound context).established false = true := by decide

private def demo (id description : String) (r : InitialRentContext) (rows : List (Branch String)) : PackageCase :=
  ⟨"LG-" ++ id,description,rows,some r.reviewedAt,[],[]⟩

private def disclosureCase (id description : String) (r : InitialRentContext) (d : InformationDossier)
    (g : ExceptionGround) : PackageCase := demo id description r (disclosureFindings d r relevant tenantAct g)

private def paymentCase (id description : String) (p : PeriodicRentPayment) (c : RentComplaint)
    (t : ComplaintTemporalReview) (v : PriceReview := ordinaryPrice lateContext) : PackageCase :=
  demo id description v.case (complaintFindings c t v ++ p.findings v c t)

def cases : List PackageCase := [
  demo "NACHTEILIGER-AUSKUNFTSVERZICHT" "Die konkret vereinbarte Klausel schränkt nach rechtlicher Prüfung die gesetzlichen Auskunftsrechte zum Nachteil des Mieters ein." context [adverseTerm.ineffectiveness context],
  demo "TEILUNWIRKSAME-MIETABREDE" "Vereinbart sind monatlich 1.100 EUR. Ohne einschlägige Ausnahme ist eine Miete von 990 EUR zulässig. Die Prüfung betrifft den überschreitenden Teil von 110 EUR." context (ordinaryPrice context).findings,
  demo "TEILUNWIRKSAMKEIT-MIT-VORMIETE" "Die bekannte Vormiete von 1.020 EUR ist höher als die reguläre Grenze. Die Vermieterin hat die Vormiete ordnungsgemäß vor der Vertragserklärung mitgeteilt." context (withFormer context properPrior).findings,
  demo "GRENZE-OFFEN-BEI-TEILAKTE" "Vereinbart sind 1.100 EUR und die reguläre Grenze beträgt 990 EUR. Ob Ausnahmen für diese Wohnung einschlägig sind, ist noch offen." context
    (⟨context,{},tenantAct,[]⟩ : PriceReview).findings,
  disclosureCase "AUSKUNFT-VORMIETE" "Vor der Vertragserklärung wird die nachgewiesene Vormiete in wahrer Höhe von 1.020 EUR unaufgefordert in Textform mitgeteilt." context properPrior .formerRent,
  disclosureCase "AUSKUNFT-MODERNISIERUNG" "Vor der Vertragserklärung wird ordnungsgemäß mitgeteilt, dass in den letzten drei Jahren qualifizierte Modernisierungen durchgeführt wurden." context ⟨key,.recentModernisation,some (letter .recentModernisation),none,.yes,.yes⟩ .recentModernisation,
  disclosureCase "AUSKUNFT-ERSTMALS-VERMIETET" "Vor der Vertragserklärung wird ordnungsgemäß über erstmalige Nutzung und Vermietung nach dem 1. Oktober 2014 informiert." context ⟨key,.newUnit,some (letter .newUnit),none,.yes,.yes⟩ .newUnit,
  disclosureCase "AUSKUNFT-UMFASSENDE-MODERNISIERUNG" "Vor der Vertragserklärung wird ordnungsgemäß über die erste Vermietung nach umfassender Modernisierung informiert." context ⟨key,.comprehensiveModernisation,some (letter .comprehensiveModernisation),none,.yes,.yes⟩ .comprehensiveModernisation,
  disclosureCase "AUSKUNFT-UNTERBLIEBEN" "Die vollständige Akte belegt ausgebliebene Auskunft zur höheren Vormiete. Eine nachgeholte Auskunft liegt ebenfalls ausdrücklich nicht vor." context omittedAndNotCured .formerRent,
  disclosureCase "AUSKUNFTSAKTE-OFFEN" "Eine mögliche Auskunft zur Vormiete vor Abgabe der Vertragserklärung ist noch nicht umfassend ermittelt." context {omittedAndNotCured with examinedAllPriorOpportunitiesAndDisclosures := .unknown} .formerRent,
  disclosureCase "ZWEIJAHRESSPERRE-NACH-NACHHOLUNG" "Die Auskunft zur höheren Vormiete wurde erstmals am 10. April 2027 formgerecht nachgeholt. Im Juni 2027 läuft die Zweijahressperre noch." context omittedAndCured .formerRent,
  disclosureCase "ZWEIJAHRESSPERRE-ABGELAUFEN" "Die Auskunft zur Vormiete wurde am 10. April 2027 formgerecht nachgeholt. Am 11. April 2029 sind im geprüften Fristmodell zwei Jahre seit Zugang abgelaufen." contextAfterTwoYears omittedAndCured .formerRent,
  disclosureCase "FORMFEHLER-NACHGEHOLT" "Die richtige Auskunft zur höheren Vormiete wurde rechtzeitig mündlich erteilt. Sie wird am 10. April 2027 in der vorgeschriebenen Form nachgeholt." context formOnlyAndCured .formerRent,
  disclosureCase "FORMFEHLER-NICHT-NACHGEHOLT" "Die inhaltlich hinreichende Vorabauskunft ist mündlich erfolgt. Die vollständige Akte weist keine Nachholung in Textform aus." context formOnlyAndNotCured .formerRent,
  paymentCase "RUECKFORDERUNG-MIT-RUEGE" "Die gesetzliche Grenze ist seit Beginn 990 EUR, gezahlt werden im Mai 1.100 EUR. Die rechtlich gültige Rüge der Anfangsmiete geht im Juni 2027 zu. Die Voraussetzungen für die Rückforderung des Überschusses sind festgestellt." oldRent earlyComplaint (complaintHorizon earlyComplaint),
  paymentCase "RUEGE-ERST-NACH-DREISSIG-MONATEN" "Die Rüge geht innerhalb des geprüften Sachverhalts erst nach Ablauf von dreißig Monaten zu. Der Mai-Zahlbetrag war bereits vorher fällig." oldRent lateComplaint (complaintHorizon lateComplaint),
  paymentCase "RUEGE-GENAU-DREISSIG-MONATE" "Die Rüge wird genau innerhalb der rechtlich bestimmten Grenze von dreißig Monaten erhoben. Das Mietverhältnis läuft noch." oldRent exactThirtyMonths (complaintHorizon exactThirtyMonths),
  paymentCase "MIETVERHAELTNIS-BEI-RUEGE-BEENDET" "Das Mietverhältnis endete bereits vor Zugang der Rüge. Geprüft wird die Rückforderung eines Betrags, der vorher fällig geworden ist." oldRent earlyComplaint afterTermination (ordinaryPrice terminatedContext),
  paymentCase "VERTRAGSENDE-BEI-RUEGE-OFFEN" "Die Rüge ging innerhalb der Dreißig-Monats-Grenze zu. Der Mai-Zahlbetrag war bereits fällig. Die Akte zum Mietzeitraum reicht nur bis vor den Rügezugang." oldRent earlyComplaint {complaintHorizon earlyComplaint with endAtReceipt := .unknown} (ordinaryPrice unclearEnd),
  paymentCase "VERTRAGSENDE-BEI-RUEGE-STREITIG" "Die Akte zum Mietzeitraum und die Rügeakte widersprechen einander darüber, ob der Vertrag beim Zugang der Rüge noch bestand. Der Mai-Zahlbetrag war bereits fällig." oldRent earlyComplaint (complaintHorizon earlyComplaint) (ordinaryPrice terminatedContext),
  paymentCase "NACH-RUEGE-FAELLIGE-MIETE" "Bei verspäteter Rüge wird der Betrag eines Zeitabschnitts im November 2029 geprüft. Dieser erst nach Zugang der Rüge fällige Betrag fällt in den verbleibenden Bereich." newRent lateComplaint (complaintHorizon lateComplaint),
  paymentCase "RUEGE-VERFEHLT-ERTEILTE-AUSKUNFT" "Die rechtlich einschlägige Auskunft ist erteilt worden. Die Rüge bezieht sich nicht auf diese Auskunft." oldRent {earlyComplaint with priorInformation := .identified [priorProper.id] .yes} (complaintHorizon earlyComplaint) (withFormer lateContext properPrior),
  paymentCase "RUEGE-BEZIEHT-SICH-AUF-AUSKUNFT" "Die Rüge bezieht sich auf die dokumentierte Vormietauskunft und berücksichtigt ihren Inhalt. Für die Mai-Zahlung wird der Überschuss über die im konkreten Vertrag zulässige Vormiete geprüft." oldRent complaintWithReference (complaintHorizon complaintWithReference) (withFormer lateContext properPrior),
  paymentCase "ERTEILTE-AUSKUNFT-IN-RUEGEAKTE-STREITIG" "Die für die Miethöhe berücksichtigte Auskunft ist dokumentiert. Die vollständig erklärte Rügeakte verneint dieselbe beachtliche Vorabauskunft." oldRent earlyComplaint (complaintHorizon earlyComplaint) (withFormer lateContext properPrior),
  demo "AUSKUNFTSVERLANGEN-MODERNISIERUNG" "Die tatsächlichen Modernisierungskosten sind für die vereinbarte Anfangsmiete maßgeblich und nicht allgemein zugänglich. Der Vermieter kann unschwer darüber berichten. Es liegt ein zugeordneter Zugang der Rechnung mit den gesetzlichen Erläuterungen vor." context (inquiryFindings infoInquiry (some detailedAnswer) context),
  demo "TATSACHE-ALLGEMEIN-ZUGAENGLICH" "Die erfragte Tatsache ist der Allgemeinheit nach ausdrücklicher Feststellung bekannt und zugänglich." context (inquiryFindings {infoInquiry with factGenerallyAccessible := .yes} none context),
  demo "MODERNISIERUNGSAUSKUNFT-OHNE-RECHNUNG" "Die rechtlich relevante Modernisierungsauskunft geht zu. Die gesetzlich geforderte Berechnung anhand tatsächlich entstandener Kosten fehlt." context (inquiryFindings infoInquiry (some {detailedAnswer with givesCalculationFromActualCosts := .no}) context),
  demo "AUSKUNFTSVERLANGEN-NUR-MUENDLICH" "Das Auskunftsverlangen ist mündlich geäußert. Der Zugang der Äußerung steht fest. Für diese Erklärung ist die gesetzliche Textform erforderlich." context (inquiryFindings {infoInquiry with document := {completeForm with readable := .no}} none context)
]

end Examples

def package : Package := ⟨"lease-initial-rent-remedies", "Auskunft, Rüge und Rückzahlung bei Anfangsmiete § 556g BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseInitialRentRemedies
