import GermanLegalLean.Statutes.BGB.MortgageDispositionAndExclusion

namespace GermanLegalLean.BGB.JointMortgageEffectsAndOwnerCharge

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money MortgageRef)
open MortgageOnMultipleParcels (WholeMortgage ParcelSecurity)
open MortgageOwnerAndDebtorProtection (SecuredPortion DebtorSatisfaction)
open MortgageDispositionAndExclusion (Waiver LongExclusion ExclusionResolution NetParcelValue JointDivisionClaim ExactShare
  totalNetValue)

abbrev ownerTransferSource := "bgb.1173.1.2.creditor-right-transfer-equivalent-to-satisfaction"
abbrev ownerMergerSource := "bgb.1173.1.2.owner-merger-equivalent-to-satisfaction"
abbrev debtorJointSource := "bgb.1174.1.1.sole-recourse-parcel-after-debtor-satisfaction-or-merger"
abbrev debtorCreditSource := "bgb.1174.2.1.partial-recourse-credited-against-parcel-owners-share"
abbrev fullWaiverSource := "bgb.1175.1.1.whole-waiver-for-all-owners"
abbrev fullWaiverDivisionSource := "bgb.1175.1.1.net-value-division-on-whole-waiver"
abbrev parcelWaiverSource := "bgb.1175.1.2.waiver-only-on-one-parcel-extinguishes-its-mortgage"
abbrev exclusionEffectsSource := "bgb.1175.2.1.same-effects-on-exclusion-under-1170"
abbrev residualCreditorSource := "bgb.1176.1.residual-creditor-protected-against-partial-acquisition"
abbrev ownerChargeConversionSource := "bgb.1177.1.1.mortgage-becomes-land-charge-without-claim"
abbrev preservedTermsSource := "bgb.1177.1.2.specified-claim-terms-retain-effect"
abbrev ownerMortgageScopeSource := "bgb.1177.2.1.owner-land-charge-rules-during-union-with-claim"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def complete (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def amount (m : Money) : String := s!"{m.units} {m.currencyUnit}"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Observation := .unknown) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then tick time else none⟩

private def timing (label : String) (refs : List String) (a b : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

structure ParcelPosition where
  parcel : String
  mortgage : String
  deriving BEq, Repr

def ParcelPosition.from (p : ParcelSecurity) : ParcelPosition :=
  let m := p.security.mortgage
  ⟨m.land.id, m.id⟩

private def ParcelPosition.scope (p : ParcelPosition) (f : WholeMortgage) (refs : List String) : Guard :=
  match f.parcel p.parcel with
  | some member => .all [member.scope f, .check "Grundstück bezeichnet gerade diese Einzelposition desselben Haftungsverbunds"
      (p == ParcelPosition.from member)]
  | none => if f.parcelsComplete == .yes then .bottom
    else premise "Zugehörigkeit des konkret bezeichneten Grundstücks zum Haftungsverbund"
      (if f.parcelsComplete == .disputed then .disputed else .unknown) refs

structure JointEvent where
  id : String
  prior : WholeMortgage
  portion : Money
  assessment : Moment
  effective : Observation := .unknown
  priorAsRecordedImmediatelyBefore : Evidence := .unknown
  deriving Repr

def JointEvent.scope (f : JointEvent) (refs : List String) : Guard := .all [f.prior.scope,
  .check "Vorgang und positiver Ausschnitt der vorherigen Gesamtsicherheit sind konkret beziffert"
    (!f.id.isEmpty && f.portion.positive && f.portion.currencyUnit == f.prior.outstanding.currencyUnit &&
      f.portion.units ≤ f.prior.outstanding.units),
  f.effective.seen f.assessment "Zeitpunkt, in dem der bezeichnete Rechtsvorgang eingetreten ist" refs,
  timing "Bestand der Gesamthypothek ist unmittelbar vor dem einschlägigen Ereignis beurteilt"
    refs (.occurred f.prior.asOf) f.effective Moment.noLaterThan,
  premise "Die rechtlich ermittelten Positionen und der Betrag aus der bezeichneten Erhebung galten unmittelbar vor dem Vorgang"
    f.priorAsRecordedImmediatelyBefore refs]

private def JointEvent.exactIdentities (f : JointEvent) (refs : List String) : Guard :=
  complete "Sämtliche von der konkreten Gesamthypothek betroffenen Grundstücke sind identifiziert" f.prior.parcelsComplete refs

open MortgageOwnerSatisfaction (RegressPosition)

structure ParcelRecourse where
  jointEvent : String
  mortgageGroup : String
  forParty : String
  position : ParcelPosition
  result : RegressPosition := .unknown
  deriving Repr

structure RecourseDossier where
  entries : List ParcelRecourse := []
  deriving Repr

private def RecourseDossier.result (d : RecourseDossier) (f : JointEvent) (person : String)
    (position : ParcelPosition) : RegressPosition :=
  match d.entries.filter (fun r => r.jointEvent == f.id && r.mortgageGroup == f.prior.id &&
      r.forParty == person && r.position == position) with
  | [r] => r.result
  | [] => .unknown
  | _ => .disputed

private def recourseExists (recourse : RegressPosition) (f : JointEvent) (person : String) (refs : List String) : Guard :=
  match recourse with
  | .recourse defendant value eligible ground => .all [
      .check "Rechtlich erheblicher Ersatzgegner und bezifferter positiver Anspruch im betroffenen Ausschnitt sind bezeichnet"
        (!defendant.isEmpty && defendant != person && value.positive && value.currencyUnit == f.portion.currencyUnit &&
          value.units ≤ f.portion.units),
      premise "Ersatzgegner ist beim Vorgang Eigentümer dieses Grundstücks oder dessen rechtlich einschlägiger Rechtsvorgänger"
        eligible refs,
      premise "Der handelnden Person steht gerade aus diesem Vorgang der bezeichnete konkrete Ersatzbetrag zu" ground refs]
  | .noRecourse verified => .deny (complete "Ersatz gegen diesen Eigentümer und seinen Rechtsvorgänger ist ausdrücklich ausgeschlossen" verified refs)
  | .unknown => gap "Ersatzanspruch für dieses Grundstück ist zu beurteilen" refs
  | .disputed => premise "Ersatzanspruch für dieses Grundstück ist streitig" .disputed refs

private def recourseAbsent (recourse : RegressPosition) (f : JointEvent) (person : String) (refs : List String) : Guard :=
  match recourse with
  | .noRecourse verified => complete "Ersatz gegen diesen Eigentümer und seinen Rechtsvorgänger ist ausdrücklich ausgeschlossen" verified refs
  | .recourse .. =>
    let found := recourseExists recourse f person refs
    if found.established then .bottom
    else if found.premises.any (·.evidence == .disputed) then premise "Ersatzrecht für dieses Grundstück ist streitig" .disputed refs
    else gap "Das angegebene Ersatzrecht belegt weder einen Ersatzanspruch noch dessen Ausschluss" refs
  | .unknown => gap "Es fehlt der Befund zum Ersatzanspruch für dieses Grundstück" refs
  | .disputed => premise "Ausschluss eines Ersatzanspruchs für dieses Grundstück ist streitig" .disputed refs

private def recourseAmount (r : RegressPosition) (unit : String) : Money :=
  match r with | .recourse _ m _ _ => m | _ => ⟨0, unit⟩

inductive OwnerEquivalentGround where
  | creditorRightTransferred (title : MortgageTransferAndLetterReliance.EstablishedClaimTransfer) (amountVerified : Evidence)
  | mergedInOwner (formerlyPersonalDebtor : String) (qualifiedMerger : Evidence)
  | unknown | disputed
  deriving Repr

structure OwnerEquivalentEvent where
  event : JointEvent
  position : ParcelPosition
  owner : String
  ownsAtEvent : Evidence := .unknown
  ownerRouteAppliesToThisCause : Evidence := .unknown
  legalGround : OwnerEquivalentGround := .unknown
  deriving Repr

private def OwnerEquivalentEvent.trigger (f : OwnerEquivalentEvent) (transfer : Bool) : Guard :=
  let e := f.event
  let source := if transfer then ownerTransferSource else ownerMergerSource
  let refs := [source]
  match f.legalGround with
  | .creditorRightTransferred title amountVerified => if !transfer then .bottom else .all [
      .check "Forderungsübergang betrifft das bezeichnete Gläubigerrecht, denselben Vorgang und den Eigentümer als Erwerber"
        (title.claim == e.prior.singleClaim && title.mortgage == f.position.mortgage && title.former == e.prior.creditor &&
          title.successor == f.owner && title.successor != title.former && !title.legalGround.isEmpty),
      timing "Übergang der Forderung und Hypothekenwirkung knüpfen an denselben Vorgang an" refs title.effectiveAt e.effective sameMoment,
      premise "Gläubigerrecht ist auf eigenständiger Rechtsgrundlage tatsächlich übergegangen"
        title.claimAlreadyPassedUnderIndependentLaw refs,
      premise "Der Forderungsübergang ist im angegebenen Betrag nachgewiesen" amountVerified refs]
  | .mergedInOwner debtor stable => if transfer then .bottom else .all [
      .check "Zuvor lagen die genau bezeichnete Forderung und ihre persönliche Schuld bei verschiedenen Personen"
        (!debtor.isEmpty && debtor != e.prior.creditor),
      premise "Vereinigung genau dieser Forderung und der zugehörigen Schuld im Eigentümer ist im bezeichneten Betrag rechtlich wirksam"
        stable refs]
  | .unknown => gap "Wirksamer Forderungsübergang oder Vereinigung in der Eigentümerperson für denselben Vorgang" refs
  | .disputed => premise "Rechtsgrund des bezeichneten Erwerbs ist streitig" .disputed refs

def OwnerEquivalentEvent.scope (f : OwnerEquivalentEvent) (transfer : Bool) : Guard :=
  let e := f.event
  let refs := [if transfer then ownerTransferSource else ownerMergerSource]
  .all [e.scope refs, f.position.scope e.prior refs,
    .check "Erwerbender Eigentümer ist bezeichnet" !f.owner.isEmpty,
    premise "Diese Person ist beim Übergang oder bei der Vereinigung Eigentümer genau dieses Grundstücks" f.ownsAtEvent refs,
    premise "Der Vorgang fällt nach Prüfung etwaiger konkurrierender Rückgriffsrechte in die Eigentümerregel"
      f.ownerRouteAppliesToThisCause refs, f.trigger transfer]

private def ownerRouteRules (f : OwnerEquivalentEvent) (d : RecourseDossier) (transfer : Bool) : List (Branch String) :=
  let e := f.event
  let source := if transfer then ownerTransferSource else ownerMergerSource
  let cases := if transfer then "1173-claim-transfer" else "1173-merger-in-owner"
  let ownRefs := [source, MortgageOwnerSatisfaction.jointEffectsSource]
  let otherRefs := ownRefs ++ [MortgageOwnerSatisfaction.jointRecourseSource]
  let common := f.scope transfer
  let own := branch (cases ++ "-owner-acquires-own-parcel-mortgage") ownRefs f.position.mortgage
    s!"{f.owner} erwirbt die Hypothek an dem eigenen Grundstück im erfassten Umfang von {amount e.portion}." common e.effective
  own :: (e.prior.parcels.filter (fun member => member.security.mortgage.land.id != f.position.parcel)).flatMap fun member =>
    let p := ParcelPosition.from member
    let r := d.result e f.owner p
    let portion := recourseAmount r e.portion.currencyUnit
    let distinctOwnership := if member.security.mortgage.owner == f.owner then
        gap "Das weitere Grundstück ist derselben Eigentümerperson zugeordnet. Ihre Rechtsposition bei Mehrfacheigentum ist eigenständig zu beurteilen" otherRefs
      else Guard.top
    let keep := recourseExists r e f.owner otherRefs
    let remove := Guard.any [recourseAbsent r e f.owner otherRefs,
      .all [keep, .check "Bezifferter Ersatz ist geringer als der gesamte hier freigewordene Umfang" (portion.units < e.portion.units)]]
    [branch (cases ++ "-other-parcel-mortgage-expires-outside-recourse") otherRefs p.mortgage
      s!"Am anderen Grundstück erlischt die Hypothek im Ausschnitt von {e.portion.units - portion.units} {e.portion.currencyUnit}, für den kein Ersatzanspruch greift."
      (.all [common, distinctOwnership, remove]) e.effective,
     branch (cases ++ "-other-parcel-mortgage-passes-with-recourse") otherRefs p.mortgage
      s!"Die Hypothek am anderen Grundstück geht im Ersatzumfang von {amount portion} auf {f.owner} über und bleibt mit der Hypothek am eigenen Grundstück verbunden."
      (.all [common, distinctOwnership, keep]) e.effective]

/-- The additions under § 1173(1)2 do not instantiate the independently implemented payment route. -/
def ownerEquivalentRules (f : OwnerEquivalentEvent) (d : RecourseDossier) : List (Branch String) :=
  ownerRouteRules f d true ++ ownerRouteRules f d false

structure JointDebtorEvent where
  event : JointEvent
  satisfaction : DebtorSatisfaction
  debtorRouteAppliesToThisCause : Evidence := .unknown
  deriving Repr

def JointDebtorEvent.scope (f : JointDebtorEvent) : Guard :=
  let a := f.satisfaction
  let e := f.event
  let refs := [debtorJointSource]
  .all [e.scope refs, a.guard,
    (ParcelPosition.mk a.land a.mortgage).scope e.prior refs,
    .check "Dieses Ereignis betrifft denselben Beleg, Anspruchsgegner, dieselbe persönlich geschuldete Forderung und denselben Betrag"
      (a.id == e.id && a.claim == e.prior.singleClaim && a.before.creditor == e.prior.creditor && a.amountSatisfied == e.portion),
    timing "Befriedigung oder Vereinigung und Prüfung nach § 1174 gehören demselben Ereignis an"
      refs a.before.atEvent e.effective sameMoment,
    premise "Die rechtliche Einordnung als persönlicher Schuldner ist auch bei einem Zusammentreffen mit Eigentümerstellung für diesen Vorgang belegt"
      f.debtorRouteAppliesToThisCause refs]

def JointDebtorEvent.soleRecourse (f : JointDebtorEvent) (d : RecourseDossier) (target : ParcelPosition) : Guard :=
  let e := f.event
  let debtor := f.satisfaction.actor
  let refs := [debtorJointSource]
  .all [f.scope, e.exactIdentities refs, target.scope e.prior refs,
    recourseExists (d.result e debtor target) e debtor refs,
    .all ((e.prior.parcels.filter (fun p => ParcelPosition.from p != target)).map fun p =>
      recourseAbsent (d.result e debtor (ParcelPosition.from p)) e debtor refs)]

def debtorJointRules (f : JointDebtorEvent) (d : RecourseDossier) (target : ParcelPosition) : List (Branch String) :=
  let e := f.event
  let debtor := f.satisfaction.actor
  let refs := [debtorJointSource]
  let sole := f.soleRecourse d target
  let share := recourseAmount (d.result e debtor target) e.portion.currencyUnit
  [branch "1174-sole-recourse-parcel-mortgage-passes-to-debtor" refs target.mortgage
      s!"Der persönliche Schuldner {debtor} erwirbt im Ersatzumfang von {amount share} die Hypothek am einzigen Grundstück mit einschlägigem Ersatzanspruch."
      sole e.effective] ++
    (e.prior.parcels.filter (fun p => ParcelPosition.from p != target)).map fun member =>
      let p := ParcelPosition.from member
      branch "1174-mortgage-expires-on-other-joint-parcel-in-affected-slice" refs p.mortgage
        s!"Am anderen Grundstück erlischt die Haftung des bisherigen Gläubigers im erfassten Umfang von {amount e.portion}. Die Zuteilung nach § 1172 wird gesondert beurteilt."
        sole e.effective

structure DebtorShareCredit where
  forEvent : String
  affectedOwner : String
  ownerAtCredit : Evidence := .unknown
  leftover : MortgageDispositionAndExclusion.JointOwnerPortfolio
  computation : JointDivisionClaim
  leftoverLegallyArisesFromSameQualifiedAct : Evidence := .unknown
  deriving Repr

def debtorShareCreditRule (f : JointDebtorEvent) (ledger : RecourseDossier) (target : ParcelPosition)
    (c : DebtorShareCredit) : Branch String :=
  let e := f.event
  let paid := e.portion
  let share := recourseAmount (ledger.result e f.satisfaction.actor target) paid.currencyUnit
  let refs := [debtorCreditSource, debtorJointSource, MortgageDispositionAndExclusion.jointSharesSource]
  let members := c.leftover.members.map fun o => ParcelPosition.mk o.portion.mortgage.land.id o.portion.mortgage.id
  let original := e.prior.parcels.map ParcelPosition.from
  let lower := match c.computation.exactShare? c.leftover with
    | some value => s!"{value.numerator}/{value.denominator} {value.currencyUnit}"
    | none => "der zu ermittelnde gesetzliche Teilbetrag"
  branch "1174-partial-debtor-transfer-credited-against-statutory-owner-share" refs target.mortgage
    s!"Der Eigentümer muss den auf den Schuldner übergegangenen Ersatzbetrag von {amount share} auf seinen gesetzlichen Anteil ({lower}) anrechnen lassen."
    (.all [f.soleRecourse ledger target,
      .check "Anrechnungsfrage betrifft einen konkreten teilweisen Ersatz aus derselben Befriedigung oder Vereinigung"
        (c.forEvent == e.id && share.units < paid.units),
      .check "Übrig bleibender Betrag betrifft die akzessorische Position derselben Gesamthypothek und die richtige Geldeinheit"
        (c.leftover.singleClaim == e.prior.singleClaim && c.leftover.nominalSlice.currencyUnit == paid.currencyUnit &&
          c.leftover.nominalSlice.units == paid.units - share.units),
      .check "Die verbliebene Zuordnung berücksichtigt dieselben Grundstücke und Hypothekenpositionen"
        (members.all original.contains && original.all members.contains),
      timing "Verbliebene Zuordnung ist auf denselben Befriedigungs- oder Vereinigungsvorgang bezogen"
        refs c.leftover.whenOwnerAllocation e.effective sameMoment,
      premise "Der angegebene Rest ist rechtlich gerade der für § 1174 und § 1172 verbleibende gemeinschaftliche Teil derselben früheren Hypothek"
        c.leftoverLegallyArisesFromSameQualifiedAct refs,
      premise "Die bisher entstandene Forderung ist im betroffenen Ausschnitt nachweislich durch das zugeordnete Ereignis erloschen"
        f.satisfaction.claimExtinguishedForThisAmount refs,
      match c.leftover.cause with
      | .extinguishedClaim .. => .top
      | .unarisenClaim .. | .pendingDelivery .. => .bottom
      | .unknown => gap "Der verbleibende Gesamtausschnitt muss aus dem Erlöschen nach § 1163 Absatz 1 Satz 2 stammen" refs
      | .disputed => premise "Entstehungsgrund des verbleibenden Gesamtausschnitts ist streitig" .disputed refs,
      .check "Zurechnung betrifft die tatsächlich berechtigte Person und das Grundstück mit dem teilweisen Ersatzanspruch"
        (c.affectedOwner == c.computation.owner && c.computation.parcel == target.parcel && c.computation.mortgage == target.mortgage),
      premise "Die Person ist beim zugeordneten Vorgang rechtlich von der Anrechnung als Eigentümer betroffen" c.ownerAtCredit refs,
      c.computation.guard c.leftover]) e.effective

inductive ReleaseScope where
  | entireJointMortgage
  | singleParcel (position : ParcelPosition)
  | unknown | disputed
  deriving Repr

structure ParcelExclusion where
  clock : LongExclusion
  finalDecision : ExclusionResolution
  excludedSlice : Money
  coversExactSliceAndBelongsToThisJointAction : Evidence := .unknown
  deriving Repr

inductive ReleasePath where
  | waiver (entries : List Waiver)
  | exclusion1170 (proceedings : List ParcelExclusion)
  | unknown | disputed
  deriving Repr

structure AllocationOwner where
  position : ParcelPosition
  who : String
  wasOwnerWhenReleaseEffective : Evidence := .unknown
  deriving Repr

structure JointRelease where
  event : JointEvent
  scopeOfRelease : ReleaseScope := .unknown
  path : ReleasePath := .unknown
  acrossParcelsOneConsistentLegalAction : Evidence := .unknown
  allocationOwners : List AllocationOwner := []
  deriving Repr

private def Waiver.bindsJointParcel (w : Waiver) (f : JointRelease) (p : ParcelPosition) (whole : Bool)
    (refs : List String) : Guard :=
  let e := f.event
  let m := w.property.mortgage
  .all [w.effective,
    .check "Verzicht deckt dieselbe Partei, Einzellast, gesicherte Forderung und denselben betroffenen Betrag"
      (w.id == e.id && w.amount == e.portion && m.id == p.mortgage && m.land.id == p.parcel &&
        m.securedClaim == e.prior.singleClaim && w.creditor == e.prior.creditor),
    match w.scope with
    | .wholeJointMortgage => .check "Gemeinschaftliche Wirkung eines Verzichts auf die Gesamthypothek" whole
    | .parcelOfJointMortgage => .check "Verzicht bezieht sich nur auf die Hypothek eines Grundstücks" !whole
    | .individualMortgage => .bottom
    | .unknown => gap "Der Verzicht ist in seinem gesamten oder grundstücksweisen Wirkungsumfang noch zu bestimmen" refs
    | .disputed => premise "Gesamter oder grundstücksweiser Verzicht ist streitig" .disputed refs,
    timing "Vollzug des Eintrags und Rechtswirkung im Gesamthypothekenbuch haben denselben maßgeblichen Zeitpunkt"
      refs w.entry.actualEntry e.effective sameMoment]

private def ParcelExclusion.bindsJointParcel (d : ParcelExclusion) (f : JointRelease) (p : ParcelPosition)
    (whole : Bool) (refs : List String) : Guard :=
  let e := f.event
  let a := d.clock.matter
  let m := a.property.mortgage
  let r := d.finalDecision
  .all [d.clock.eligible,
    .check "Ausschließung betrifft genau dieses Grundstück, die richtige Hypothek und denselben Betrag im Verfahren nach § 1170"
      (m.id == p.mortgage && m.land.id == p.parcel && m.securedClaim == e.prior.singleClaim &&
        r.mortgage == p.mortgage && r.land == p.parcel && r.proceeding == a.id && !r.id.isEmpty &&
        !r.court.isEmpty && r.route == .tenYears && d.excludedSlice == e.portion &&
        d.excludedSlice.currencyUnit == a.property.nominal.currencyUnit && d.excludedSlice.units ≤ a.property.nominal.units),
    match d.clock.scope with
    | .wholeJointMortgage => .check "Die Ausschließung erfasst die Gesamthypothek" whole
    | .parcelOfJointMortgage => .check "Die Ausschließung erfasst nur die Hypothek eines Grundstücks" !whole
    | .individualMortgage => .bottom
    | .unknown => gap "Der Umfang des § 1170-Verfahrens ist für die Gesamthypothek noch zu bestimmen" refs
    | .disputed => premise "Umfang des § 1170-Verfahrens ist streitig" .disputed refs,
    premise "Gerade dieser Ausschließungsbeschluss betrifft den rechtlich geprüften Ausschnitt derselben Gesamthypothek"
      d.coversExactSliceAndBelongsToThisJointAction refs,
    r.filed.seen e.assessment "Dem Beschluss zugrunde liegendes Verfahren wurde eröffnet" refs,
    r.resolved.seen e.assessment "Ausschließungsbeschluss ist ergangen" refs,
    timing "Der Beschluss folgt auf den Antrag in demselben Verfahren" refs r.filed r.resolved Moment.noLaterThan,
    timing "Die für den Beschluss geprüften Aufgebotsvoraussetzungen liegen spätestens beim Beschluss vor"
      refs (.occurred a.review) r.resolved Moment.noLaterThan,
    timing "Rechtskraft folgt dem Beschluss" refs r.resolved r.final Moment.noLaterThan,
    timing "Rechtskraft und Wirksamkeit des Ausschnitts der Gesamthypothek sind richtig zeitlich zugeordnet"
      refs r.final e.effective sameMoment,
    premise "Das Gericht schließt genau das unbekannte Gläubigerrecht wirksam aus" r.excludesThisCreditorFromThisRight refs,
    premise "Das einschlägige Verfahren und die Entscheidung sind rechtlich wirksam" r.procedureLegallyEffective refs,
    premise "Die Rechtskraft dieser konkreten Entscheidung ist im richtigen Zeitpunkt belegt" r.finalityLegallyEstablished refs]

private def JointRelease.requiredPositions (f : JointRelease) (entire : Bool) : List ParcelPosition :=
  if entire then f.event.prior.parcels.map ParcelPosition.from
  else match f.scopeOfRelease with | .singleParcel p => [p] | _ => []

private def JointRelease.scopeGuard (f : JointRelease) (entire : Bool) (refs : List String) : Guard :=
  match f.scopeOfRelease with
  | .entireJointMortgage => .all [.check "Der Rechtsvorgang erfasst alle Grundstücke der Gesamthypothek" entire,
      f.event.exactIdentities refs]
  | .singleParcel p => .all [.check "Der Rechtsvorgang erfasst nur dieses bezeichnete Grundstück" !entire,
      p.scope f.event.prior refs]
  | .unknown => gap "Rechtsvorgang betrifft die Gesamthypothek oder nur eine Einzelposition in ihr" refs
  | .disputed => premise "Wirkungsumfang der Verfügung oder Ausschließung ist streitig" .disputed refs

private def guardReleaseRows {α : Type} (rows : List α) (position : α → ParcelPosition) (required : List ParcelPosition)
    (qualifies : α → ParcelPosition → Guard) (refs : List String) : Guard :=
  .all [.check "Es sind nur Einträge zum für diese Variante ausgewiesenen Grundstücksumfang zugeordnet"
      (rows.all (fun r => required.contains (position r))),
    .all (required.map fun p =>
      match rows.filter (fun r => position r == p) with
      | [r] => qualifies r p
      | [] => gap s!"Vollzogenes Rechtsereignis für Grundstück {p.parcel} fehlt" refs
      | _ => premise s!"Mehrere konkurrierende Vollzugsbelege für {p.parcel}" .disputed refs)]

def JointRelease.guard (f : JointRelease) (entire byExclusion : Bool) : Guard :=
  let refs := [if entire then fullWaiverSource else parcelWaiverSource] ++
    if byExclusion then [exclusionEffectsSource, MortgageDispositionAndExclusion.creditorUnknownSource]
    else [MortgageDispositionAndExclusion.waiverEntrySource]
  let required := f.requiredPositions entire
  let route := match f.path with
    | .waiver rows => if byExclusion then Guard.bottom else
      guardReleaseRows rows (fun w => ⟨w.property.mortgage.land.id, w.property.mortgage.id⟩)
        required (fun w p => Waiver.bindsJointParcel w f p entire refs) refs
    | .exclusion1170 rows => if !byExclusion then .bottom else
      guardReleaseRows rows (fun d => ⟨d.clock.matter.property.mortgage.land.id, d.clock.matter.property.mortgage.id⟩)
        required (fun d p => d.bindsJointParcel f p entire refs) refs
    | .unknown => gap "Der Verzicht oder eine Ausschließung nach § 1170 sind rechtlich zuzuordnen" refs
    | .disputed => premise "Der Rechtsgrund des Verlusts der Gläubigerposition ist streitig" .disputed refs
  let coverage := match f.scopeOfRelease with
    | .entireJointMortgage => if !entire then Guard.top else route
    | .singleParcel _ => if entire then .top else route
    | _ => .top
  .all [f.event.scope refs, f.scopeGuard entire refs,
    premise "Alle Belege betreffen denselben rechtlich einheitlichen Vorgang im angegebenen Umfang"
      f.acrossParcelsOneConsistentLegalAction refs, coverage]

private def JointRelease.coOwners (f : JointRelease) (refs : List String) : Guard :=
  let positions := f.requiredPositions true
  guardReleaseRows f.allocationOwners (·.position) positions (fun owner _ => .all [
    .check "Zugeordneter Eigentümer des belasteten Grundstücks ist bezeichnet" !owner.who.isEmpty,
    premise "Diese Person ist beim Wirksamwerden für das zugeordnete Grundstück Eigentümer"
      owner.wasOwnerWhenReleaseEffective refs]) refs

private def jointReleaseRoute (f : JointRelease) (entire byExclusion : Bool) : Branch String :=
  let e := f.event
  let source := if entire then fullWaiverSource else parcelWaiverSource
  let refs := if byExclusion then [exclusionEffectsSource, source] else [source]
  let id := if byExclusion then "1175-1170-final-exclusion" else "1175-effective-waiver"
  let effect := f.guard entire byExclusion
  if entire then
    let names := f.allocationOwners.map (fun p => s!"{p.who} für {p.position.parcel}")
    branch (id ++ "-joint-ownership-assignment") refs e.prior.id
      s!"Die Gesamthypothek im betroffenen Umfang von {amount e.portion} fällt den beim Ereignis berechtigten Eigentümern gemeinschaftlich zu ({String.intercalate ", " names})."
      (.all [effect, f.coOwners refs]) e.effective
  else
    let target := match f.scopeOfRelease with | .singleParcel p => p.mortgage | _ => e.prior.id
    branch (id ++ "-extinction-only-for-the-affected-parcel") refs target
      s!"Die Hypothek erlischt in Höhe von {amount e.portion} an genau dem betroffenen Grundstück. An anderen Grundstücken tritt diese Erlöschensfolge aus diesem Vorgang nicht ein."
      effect e.effective

def jointReleaseRules (f : JointRelease) : List (Branch String) :=
  [jointReleaseRoute f true false, jointReleaseRoute f false false,
   jointReleaseRoute f true true, jointReleaseRoute f false true]

structure ReleaseDivision where
  action : String
  computation : JointDivisionClaim
  deriving Repr

def ReleaseDivision.exactShare (d : ReleaseDivision) (f : JointRelease) : Option ExactShare := do
  let c := d.computation
  let v ← c.values.find? fun v => v.parcel == c.parcel && v.mortgage == c.mortgage
  let total := totalNetValue c.values
  if total == 0 then none else some ⟨f.event.portion.units * v.netUnits, total, f.event.portion.currencyUnit⟩

private def ReleaseDivision.valuation (d : ReleaseDivision) (f : JointRelease) (refs : List String) : Guard :=
  let c := d.computation
  let e := f.event
  let unit := e.portion.currencyUnit
  .all [complete "Werte werden auf denselben rechtlich maßgeblichen Bewertungsstichtag bezogen"
      c.valuesUseSameVerifiedValuationDate refs,
    guardReleaseRows c.values (fun v => ⟨v.parcel, v.mortgage⟩) (f.requiredPositions true) (fun v _ => .all [
      .check "Der ermittelte Wert und die vorrangigen Belastungen haben dieselbe Einheit wie die Hypothek"
        (v.marketValue.currencyUnit == unit && v.priorCharges.currencyUnit == unit),
      complete "Rechtlich erheblicher Grundstückswert und alle vorrangigen Belastungen sind bestimmt"
        v.bothValuationsLegallyEstablished refs,
      complete "Sämtliche einschlägigen vorrangigen Belastungen sind in die Nettowertrechnung einbezogen"
        v.allRelevantPriorChargesIncluded refs,
      if v.priorCharges.units ≤ v.marketValue.units then .top
      else gap "Vorrang höher als Grundstückswert liegt außerhalb der hier geprüften nichtnegativen Wertrechnung" refs]) refs,
    if totalNetValue c.values > 0 then .top else gap "Der gesamte Nettowert ist noch positiv zu bestimmen" refs]

def releaseDivisionRules (f : JointRelease) (d : ReleaseDivision) : List (Branch String) :=
  let e := f.event
  let c := d.computation
  let p : ParcelPosition := ⟨c.parcel, c.mortgage⟩
  let refs := [fullWaiverDivisionSource, MortgageDispositionAndExclusion.jointSharesSource,
    MortgageDispositionAndExclusion.jointNetValueSource]
  let total := match d.exactShare f with
    | some share => s!"{share.numerator}/{share.denominator} {share.currencyUnit}"
    | none => "ein noch zu bestimmender Teilbetrag"
  [false, true].map fun exclusion =>
    let r := if exclusion then exclusionEffectsSource :: refs else refs
    let title := jointReleaseRoute f true exclusion
    let context := Guard.all [title.guard, .check "Verlangen betrifft denselben vollzogenen Vorgang und die berechtigte Eigentümerperson"
        (!c.id.isEmpty && d.action == e.id && f.allocationOwners.any (fun o => o.who == c.owner && o.position == p)),
      premise "Eine vom gesetzlichen Maßstab abweichende Vereinbarung ist ausgeschlossen" c.noDifferentAgreement r,
      d.valuation f r]
    branch (if exclusion then "1175-1170-remnant-owners-may-claim-net-value-allotment" else
      "1175-waiver-remnant-owners-may-claim-net-value-allotment") r p.mortgage
      s!"{c.owner} kann auf dem bezeichneten Grundstück Beschränkung und Zuteilung nach § 1172 Absatz 2 im berechneten Nettowertverhältnis ({total}) verlangen."
      context e.effective

def releaseDivisionEntryRules (f : JointRelease) (d : ReleaseDivision)
    (entry : MortgageDispositionAndExclusion.DividedAllocationEntry) : List (Branch String) :=
  let e := f.event
  let c := d.computation
  (releaseDivisionRules f d).map fun request =>
    let refs := request.sources ++ [MortgageOnMultipleParcels.allocationSource, MortgageOnMultipleParcels.allocationProcedureSource]
    branch (request.id ++ "-effectuated") refs c.mortgage
      "Die Hypothek ist durch rechtlich wirksame Verteilung auf den berechneten Anteil beschränkt und dem nachgewiesenen Eigentümer zugeteilt."
      (.all [request.guard,
        .check "Vollzug betrifft genau den Verteilungsantrag, die Gesamthypothek, das Grundstück und die dort berechtigte Person"
          (entry.division == c.id && entry.portfolio == e.prior.id && entry.parcel == c.parcel &&
            entry.mortgage == c.mortgage && entry.allottedTo == c.owner),
        match d.exactShare f with
        | some share => .check "Das Ergebnis des Vollzugs entspricht betragsgenau der gesetzlich errechneten Quote"
            (entry.appliedShare.sameAmount share)
        | none => gap "Vergleichsbetrag des Vollzugs ist noch zu ermitteln" refs,
        entry.entered.seen e.assessment "Der auf diesen Antrag bezogene Grundbuchvollzug ist erfolgt" refs,
        timing "Die Zuteilung setzt die bereits wirksame gemeinschaftliche Zuordnung voraus" refs e.effective entry.entered Moment.noLaterThan,
        premise "Empfangende Person ist beim Vollzug zuteilungsberechtigter Eigentümer" entry.allottedToIsQualifiedOwnerAtEntry refs,
        premise "Das entsprechende Verfahren nach § 1132 Absatz 2 ist rechtlich vollständig und wirksam abgeschlossen"
          entry.distributionAccordingTo1132Completed refs]) entry.entered

inductive PartialAcquisitionGround where
  | section1163 | section1164 | section1168 | section1172 | section1173 | section1174 | section1175
  | other | unknown | disputed
  deriving Repr

private def PartialAcquisitionGround.references : PartialAcquisitionGround → List String
  | .section1163 => [MortgageOwnerAndDebtorProtection.extinguishmentSource]
  | .section1164 => [MortgageOwnerAndDebtorProtection.recourseTransferSource]
  | .section1168 => [MortgageDispositionAndExclusion.waiverAcquisitionSource]
  | .section1172 => [MortgageDispositionAndExclusion.jointOwnerSource]
  | .section1173 => [MortgageOwnerSatisfaction.jointEffectsSource]
  | .section1174 => [debtorJointSource]
  | .section1175 => [fullWaiverSource]
  | _ => []

structure ResidualPriorityCase where
  acquisitionId : String
  security : SecuredPortion
  firstCreditor : String
  acquiringParty : String
  acquiredAt : Observation := .unknown
  ground : PartialAcquisitionGround := .unknown
  acquiredByThisParty : Money
  entireAffectedSlice : Money
  retainsByCreditor : Money
  priorCreditorAtAcquisition : Evidence := .unknown
  sameSliceAtAcquisitionAndNow : Evidence := .unknown
  qualifyingGroundAndAmountLegallyEstablished : Evidence := .unknown
  remainingPriorityStillBelongsToCreditor : Evidence := .unknown
  deriving Repr

def ResidualPriorityCase.guard (a : ResidualPriorityCase) : Guard :=
  let s := a.security
  let unit := s.nominal.currencyUnit
  let refs := residualCreditorSource :: a.ground.references
  .all [s.guard a.acquiredAt refs,
    .check "Teilübergang und bisheriger dinglicher Gläubiger sind konkret bezeichnet"
      (!a.acquisitionId.isEmpty && !a.firstCreditor.isEmpty && !a.acquiringParty.isEmpty && a.firstCreditor != a.acquiringParty),
    .check "Gesamtumfang des teilweisen Vorgangs und der beim Gläubiger verbliebene Betrag erschöpfen nur gemeinsam die ursprüngliche Bezugsposition"
      (a.entireAffectedSlice.positive && a.acquiredByThisParty.positive && a.retainsByCreditor.positive &&
        a.acquiredByThisParty.currencyUnit == unit && a.entireAffectedSlice.currencyUnit == unit &&
        a.retainsByCreditor.currencyUnit == unit && a.acquiredByThisParty.units ≤ a.entireAffectedSlice.units &&
        a.entireAffectedSlice.units + a.retainsByCreditor.units == s.nominal.units),
    premise "Diese Person ist die Gläubigerperson, der die verbleibende Hypothek unmittelbar vor dem Vorgang zustand"
      a.priorCreditorAtAcquisition refs,
    premise "Beide Teilbeträge gehören rechtlich zum selben hypothekarischen Ausgangsbestand" a.sameSliceAtAcquisitionAndNow refs,
    match a.ground with
    | .other => .bottom
    | .unknown => gap "Erwerbstatbestand aus den in § 1176 genannten Vorschriften" refs
    | .disputed => premise "Gesetzlicher Erwerbstatbestand des Teilbetrags ist streitig" .disputed refs
    | _ => premise "Genau der bezeichnete Erwerb aus einer der genannten Vorschriften ist für Partei und Betrag rechtlich belegt"
        a.qualifyingGroundAndAmountLegallyEstablished refs,
    premise "Die Hypothek im verbleibenden Betrag steht dem Gläubiger weiterhin zu" a.remainingPriorityStillBelongsToCreditor refs]

def residualPriorityRule (a : ResidualPriorityCase) : Branch String :=
  let refs := residualCreditorSource :: a.ground.references
  branch "1176-acquired-part-cannot-be-enforced-to-remaining-creditors-detriment" refs a.security.mortgage.id
    s!"Die auf {a.acquiringParty} entfallene Teilhypothek über {amount a.acquiredByThisParty} darf den Gläubiger in seinem verbleibenden Umfang von {amount a.retainsByCreditor} nicht benachteiligen."
    a.guard a.acquiredAt

structure AdversePursuit where
  acquisition : String
  mortgage : String
  pursuedBy : String
  protectedCreditor : String
  asserted : Observation := .unknown
  legallyImpedesThisProtectedSlice : Evidence := .unknown
  deriving Repr

def adversePursuitRule (a : ResidualPriorityCase) (p : AdversePursuit) : Branch String :=
  let s := a.security
  let refs := residualCreditorSource :: a.ground.references
  branch "1176-this-pursuit-is-barred-as-detrimental-to-the-remaining-part" refs s.mortgage.id
    "Die konkret bezeichnete Geltendmachung ist im Verhältnis zur beim Gläubiger verbliebenen Hypothek wegen des festgestellten Nachteils ausgeschlossen."
    (.all [a.guard, .check "Geltendmachung beansprucht gerade den erworbenen Ausschnitt gegenüber dem geschützten Restgläubiger"
        (p.acquisition == a.acquisitionId && p.mortgage == s.mortgage.id && p.pursuedBy == a.acquiringParty &&
          p.protectedCreditor == a.firstCreditor),
      p.asserted.seen s.mortgage.asOf "Die rechtlich untersuchte Geltendmachung ist erfolgt" refs,
      timing "Der Ausschluss der Geltendmachung wird nach dem Erwerb geprüft" refs a.acquiredAt p.asserted Moment.noLaterThan,
      premise "Diese konkrete Geltendmachung würde rechtlich gerade die verbleibende Hypothekenposition benachteiligen"
        p.legallyImpedesThisProtectedSlice refs]) p.asserted

inductive ClaimAtUnion where
  | alsoOwns (legallyOwnsThisClaim : Evidence)
  | doesNotOwn (ownershipLegallyRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

inductive UnionHistory where
  | uninterruptedThrough (through : Moment) (sameUnionContinuedThroughout : Evidence)
  | ceased (atDate : Observation) (endsThisParticularUnion : Evidence)
  | unknown | disputed
  deriving Repr

structure MortgageLandUnion where
  id : String
  security : SecuredPortion
  owner : String
  unionAt : Observation := .unknown
  ownedLandAtUnion : Evidence := .unknown
  heldMortgageAtUnion : Evidence := .unknown
  positionsActuallyUnitedThen : Evidence := .unknown
  claimAtUnion : ClaimAtUnion := .unknown
  continuity : UnionHistory := .unknown
  deriving Repr

private def MortgageLandUnion.scope (f : MortgageLandUnion) (refs : List String) : Guard :=
  .all [f.security.guard f.unionAt refs,
    .check "Vereinigung und rechtlich einschlägige Eigentümerperson sind konkret bezeichnet" (!f.id.isEmpty && !f.owner.isEmpty),
    premise "Diese Person ist beim Ereignis Eigentümer des konkret bezeichneten Grundstücks" f.ownedLandAtUnion refs,
    premise "Diese Person hält bei diesem Ereignis im geprüften Ausschnitt die genau bezeichnete Hypothek" f.heldMortgageAtUnion refs,
    premise "Die beiden Rechtspositionen vereinigen sich zu diesem Zeitpunkt in dieser Person" f.positionsActuallyUnitedThen refs]

private def MortgageLandUnion.claimGuard (f : MortgageLandUnion) (withClaim : Bool) (refs : List String) : Guard :=
  match f.claimAtUnion with
  | .alsoOwns proof => if withClaim then premise "Dieselbe Person hält bei der Vereinigung auch die gesicherte Forderung" proof refs
    else .deny (premise "Die Person ist bei der Vereinigung auch Forderungsinhaber" proof refs)
  | .doesNotOwn proof => if withClaim then .deny (premise "Forderungsinhaberschaft bei der Vereinigung ist ausdrücklich ausgeschlossen" proof refs)
    else premise "Der Eigentümer hält bei der Vereinigung nicht zugleich die gesicherte Forderung" proof refs
  | .unknown => gap "Inhaberschaft an genau der gesicherten Forderung im Zeitpunkt der Vereinigung" refs
  | .disputed => premise "Inhaberschaft an der Forderung im maßgeblichen Zeitpunkt ist streitig" .disputed refs

private def MortgageLandUnion.persisted (f : MortgageLandUnion) : Guard :=
  let refs := [ownerMortgageScopeSource]
  let current := f.security.mortgage.asOf
  match f.continuity with
  | .uninterruptedThrough time known =>
    if current.noLaterThan time then premise "Vereinigung einschließlich derselben Forderung besteht durchgehend bis zur Prüfung fort" known refs
    else gap "Zeitlicher Nachweis des Fortbestands reicht nicht bis zur aktuellen Prüfung" refs
  | .ceased ends known => .all [
      premise "Das bekannte Ende betrifft gerade die Vereinigung dieser Positionen" known refs,
      timing "Ende liegt nach Begründung der Vereinigung" refs f.unionAt ends fun start stop =>
        start.noLaterThan stop && !stop.noLaterThan start,
      timing "Bewertungszeitpunkt liegt vor dem Ende der Vereinigung"
        refs (.occurred current) ends fun checkTime stop => checkTime.noLaterThan stop && !stop.noLaterThan checkTime]
  | .unknown => gap "Fortbestand der in derselben Person vereinigten Rechte am Bewertungszeitpunkt" refs
  | .disputed => premise "Fortbestand derselben Vereinigung ist streitig" .disputed refs

def ownerChargeConversionRule (f : MortgageLandUnion) : Branch String :=
  let refs := [ownerChargeConversionSource]
  branch "1177-owner-without-personal-claim-gets-land-charge-by-conversion" refs f.security.mortgage.id
    s!"Mit der Vereinigung von Hypothek und Eigentum bei {f.owner} ohne Forderungsinhaberschaft wandelt sich die Hypothek in eine Grundschuld um."
    (.all [f.scope refs, f.claimGuard false refs]) f.unionAt

def ownerChargeRegimeRules (f : MortgageLandUnion) : List (Branch String) :=
  let refs := [ownerMortgageScopeSource]
  let base := Guard.all [f.scope refs, f.claimGuard true refs]
  [branch "1177-owner-land-charge-regime-applies-at-union-with-secured-claim" refs f.security.mortgage.id
      "Beim festgestellten Zusammentreffen von Eigentum, Hypothek und Forderung bestimmen die Vorschriften zur Eigentümergrundschuld die Rechte aus der Hypothek für die Dauer der Vereinigung."
      base f.unionAt,
   branch "1177-owner-land-charge-regime-active-at-review" refs f.security.mortgage.id
      "Die Rechte der Eigentümerin oder des Eigentümers aus der Hypothek bestimmen sich zum Bewertungszeitpunkt wegen der fortbestehenden Vereinigung nach den Vorschriften über die Eigentümergrundschuld."
      (.all [base, f.persisted]) (.occurred f.security.mortgage.asOf)]

inductive RetainedTermKind where
  | interestBearing | rate | dateOfPayment | notice | placeOfPayment
  deriving BEq, Repr

private def RetainedTermKind.label : RetainedTermKind → String
  | .interestBearing => "Verzinslichkeit" | .rate => "Zinssatz" | .dateOfPayment => "Zahlungszeit"
  | .notice => "Kündigung" | .placeOfPayment => "Zahlungsort"

inductive RetainedTerm where
  | interestBearing (enabled : Bool)
  | rate (value : MortgageEstablishmentAndScope.Rate)
  | paymentTime (legallyDeterminedClause : String)
  | notice (legallyDeterminedClause : String)
  | paymentPlace (legallyDeterminedPlace : String)
  | none (kind : RetainedTermKind) (provedNoClause : Evidence)
  | unknown (kind : RetainedTermKind)
  | disputed (kind : RetainedTermKind)
  deriving Repr

private def RetainedTerm.kind : RetainedTerm → RetainedTermKind
  | .interestBearing _ => .interestBearing | .rate _ => .rate | .paymentTime _ => .dateOfPayment
  | .notice _ => .notice | .paymentPlace _ => .placeOfPayment
  | .none kind _ | .unknown kind | .disputed kind => kind

private def RetainedTerm.assessment (term : RetainedTerm) (refs : List String) : String × Guard :=
  match term with
  | .interestBearing flag => (if flag then "Verzinslichkeit vereinbart" else "Zinsfreiheit vereinbart", .top)
  | .rate r => (s!"{r.num}/{r.den} Prozent", .check "Bestimmter Zinssatz hat einen positiven Nenner" r.valid)
  | .paymentTime clause | .notice clause | .paymentPlace clause =>
    (clause, .check "Rechtlich einschlägige Bestimmung ist konkret bezeichnet" !clause.isEmpty)
  | .none _ verified => ("kein festgelegter Inhalt", .deny (complete "Eine einschlägige ursprüngliche Bestimmung wurde ausgeschlossen" verified refs))
  | .unknown kind => ("offen", gap (kind.label ++ " der genau bezeichneten Forderung ist noch festzustellen") refs)
  | .disputed kind => ("streitig", premise (kind.label ++ " der bezeichneten Forderung ist streitig") .disputed refs)

structure ClaimTermDossier where
  union : String
  claim : String
  terms : List RetainedTerm
  termsForClaimAtUnionIndependentlyEstablished : Evidence := .unknown
  deriving Repr

def retainedTermRules (f : MortgageLandUnion) (details : ClaimTermDossier) : List (Branch String) :=
  let m := f.security.mortgage
  let refs := [preservedTermsSource, ownerChargeConversionSource]
  let basis := (ownerChargeConversionRule f).guard
  let applies := branch "1177-statutory-list-of-claim-terms-remains-in-force" refs m.id
    "Bei der Umwandlung bleiben die für die Forderung getroffenen Bestimmungen über Verzinslichkeit, Zinssatz, Zahlungszeit, Kündigung und Zahlungsort maßgebend."
    basis f.unionAt
  applies :: details.terms.map fun term =>
    let (value, condition) := term.assessment refs
    let field := term.kind.label
    branch "1177-specified-claim-term-continues-for-the-land-charge" refs (m.id ++ ", " ++ field)
      s!"Für die Grundschuld bleibt die rechtlich festgestellte Forderungsbestimmung zu {field} maßgebend ({value})."
      (.all [basis, .check "Die Bestimmung betrifft die eigene gesicherte Forderung beim genau zugeordneten Umwandlungsvorgang"
          (details.union == f.id && details.claim == m.securedClaim),
        premise "Bezeichnete Bestimmung gilt rechtlich für die Forderung in dem für die Vereinigung relevanten Zeitpunkt"
          details.termsForClaimAtUnionIndependentlyEstablished refs,
        if (details.terms.filter (fun v => v.kind == term.kind)).length == 1 then condition
        else premise ("Mehrere Belege für dieselbe Forderungsbestimmung zu " ++ field) .disputed refs]) f.unionAt

private def has (rules : List (Branch String)) (id : String) (subject : String) : Bool :=
  rules.any fun b => b.id == id && b.subject == subject && b.supported
private def openBy (b : Branch String) : Bool := !b.supported && !(b.guard.established false)
private def branchFor (rules : List (Branch String)) (id : String) (subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def statusOf (rules : List (Branch String)) (id : String) (subject : String) (status : Branch String → Bool) : Bool :=
  ((branchFor rules id subject).map status).getD false

private def date (y : Std.Time.Year.Offset) (mo : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y mo d, 0⟩
private def moment (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation :=
  .occurred (date 2028 m d)
private def cents (n : Nat) : Money := ⟨n, "EUR-Cent"⟩
private def now := date 2028 12 4
private def beforeAction := date 2028 4 5
private def didAct := moment 4 6
private def opened := Observation.occurred (date 2005 3 12)
private def aPos : ParcelPosition := ⟨"Grundstück A", "Hypothek A"⟩
private def bPos : ParcelPosition := ⟨"Grundstück B", "Hypothek B"⟩
private def cPos : ParcelPosition := ⟨"Grundstück C", "Hypothek C"⟩
private def groupId := "Gesamthypothek G"
private def loan := "Forderung F"
private def bank := "Bank Alt"
private def makeMortgage (pos : ParcelPosition) (owner : String) (assessed : Moment) : MortgageRef :=
  ⟨pos.mortgage, ⟨pos.parcel, .land⟩, owner, bank, loan, .yes, assessed⟩
private def makeParcel (pos : ParcelPosition) (owner : String) : ParcelSecurity :=
  ⟨⟨makeMortgage pos owner beforeAction, opened, .yes, .yes⟩, groupId, .yes⟩
private def aParcel := makeParcel aPos "Marta"
private def bParcel := makeParcel bPos "Piet"
private def cParcel := makeParcel cPos "Cem"
private def stock : WholeMortgage := ⟨groupId, bank, loan, beforeAction, cents 10000, .yes, [aParcel, bParcel, cParcel], .yes⟩
private def event : JointEvent := ⟨"Vorgang V", stock, cents 10000, now, didAct, .yes⟩
private def secured (p : ParcelSecurity) : SecuredPortion :=
  ⟨"Gesicherter Betrag für " ++ p.security.mortgage.id, { p.security.mortgage with asOf := now }, cents 10000, opened, .yes, .yes⟩
private def aPart := secured aParcel
private def bPart := secured bParcel
private def cPart := secured cParcel

private def transfer : MortgageTransferAndLetterReliance.EstablishedClaimTransfer :=
  ⟨loan, aPos.mortgage, bank, "Marta", "Für das Gläubigerrecht wirksame Abtretung", didAct, .yes, .no⟩
private def ownerTransfer : OwnerEquivalentEvent := ⟨event, aPos, "Marta", .yes, .yes,
  .creditorRightTransferred transfer .yes⟩
private def unresolvedTransfer : OwnerEquivalentEvent := { ownerTransfer with
  legalGround := .creditorRightTransferred { transfer with claimAlreadyPassedUnderIndependentLaw := .unknown } .yes }
private def laterTransfer : OwnerEquivalentEvent := { ownerTransfer with
  legalGround := .creditorRightTransferred { transfer with effectiveAt := moment 4 10 } .yes }
private def ownerMerger := { ownerTransfer with legalGround := .mergedInOwner "Marta" .yes }
private def ownerCreditorMerge := { ownerTransfer with
  event := { event with prior := { stock with parcels := [makeParcel aPos bank, bParcel, cParcel] } }
  owner := bank
  legalGround := .mergedInOwner "Dario" .yes }
private def simultaneousOwners := { ownerTransfer with
  event := { event with prior := { stock with parcels := [aParcel, makeParcel bPos "Marta", cParcel] } } }

private def recourse (owner : String) (p : ParcelPosition) (result : RegressPosition) : ParcelRecourse :=
  ⟨event.id, stock.id, owner, p, result⟩
private def ownerRecourse : RecourseDossier := ⟨[
  recourse "Marta" bPos (.recourse "Piet" (cents 4000) .yes .yes),
  recourse "Marta" cPos (.noRecourse .yes)]⟩

private def darioBefore : MortgageOwnerAndDebtorProtection.DebtorPosition :=
  ⟨aPart, "Marta", "Dario", bank, didAct, .yes, .yes, .yes, .yes⟩
private def payment : DebtorSatisfaction := ⟨event.id, aPos.mortgage, aPos.parcel, loan, "Dario", darioBefore,
  cents 10000, .satisfaction .yes, .yes⟩
private def debtorPaid : JointDebtorEvent := ⟨event, payment, .yes⟩
private def debtorMerged : JointDebtorEvent := { debtorPaid with satisfaction := { payment with method := .merger "Dario" .yes } }
private def onlyB : RecourseDossier := ⟨[recourse "Dario" aPos (.noRecourse .yes),
  recourse "Dario" bPos (.recourse "Voreigentümerin Uli" (cents 4000) .yes .yes), recourse "Dario" cPos (.noRecourse .yes)]⟩
private def twoRecourses : RecourseDossier := ⟨onlyB.entries.map fun r =>
  if r.position == cPos then { r with result := .recourse "Cem" (cents 1500) .yes .yes } else r⟩
private def missingC : RecourseDossier := ⟨onlyB.entries.filter (·.position != cPos)⟩
private def wrongTransaction : RecourseDossier := ⟨onlyB.entries.map fun r =>
  if r.position == cPos then { r with jointEvent := "Fremde Zahlung" } else r⟩

private def va : NetParcelValue := ⟨aPos.parcel, aPos.mortgage, cents 1200, cents 200, .yes, .yes⟩
private def vb : NetParcelValue := ⟨bPos.parcel, bPos.mortgage, cents 1250, cents 250, .yes, .yes⟩
private def vc : NetParcelValue := ⟨cPos.parcel, cPos.mortgage, cents 600, cents 100, .yes, .yes⟩
private def remainingOwnerPortfolio : MortgageDispositionAndExclusion.JointOwnerPortfolio :=
  ⟨"Rest aus G", loan, cents 6000, didAct, [⟨aPart, "Marta", didAct, .yes⟩, ⟨bPart, "Piet", didAct, .yes⟩,
    ⟨cPart, "Cem", didAct, .yes⟩], .yes, .yes, .extinguishedClaim .yes .yes⟩
private def bClaim : JointDivisionClaim := ⟨"Zuteilung B", "Piet", bPos.parcel, bPos.mortgage, .yes, [va, vb, vc], .yes⟩
private def aClaim : JointDivisionClaim := { bClaim with id := "Zuteilung A", owner := "Marta", parcel := aPos.parcel, mortgage := aPos.mortgage }
private def chargeCredit : DebtorShareCredit := ⟨event.id, "Piet", .yes, remainingOwnerPortfolio, bClaim, .yes⟩
private def creditForUnarisenCause : DebtorShareCredit := { chargeCredit with
  leftover := { remainingOwnerPortfolio with cause := .unarisenClaim .yes } }

private def linkedWaiver (p : ParcelSecurity) (joint : Bool) : Waiver :=
  let m := p.security.mortgage
  { id := event.id, property := secured p, creditor := bank, registry := "Grundbuchamt G", registryCompetent := .yes
    ownerOnDeclaration := m.owner, ownerAtEntry := m.owner, ownsAtEntry := .yes
    declared := moment 4 2, recipient := .registry "Grundbuchamt G"
    scope := if joint then .wholeJointMortgage else .parcelOfJointMortgage
    amount := event.portion, rightAndAuthorityAtDeclaration := .yes, declarationLegallyEffectiveOtherwise := .yes
    waiverUsesOrdinaryRegistrationRegime := .yes, declarationContinuesAtEntry := .yes
    entry := ⟨event.id, "Grundbuchamt G", m.id, m.land.id, event.portion, didAct, .yes⟩
    affectedThirdRights := ⟨[], .yes⟩, restriction := .noneRelevant }
private def coOwners : List AllocationOwner := [⟨aPos, "Marta", .yes⟩, ⟨bPos, "Piet", .yes⟩, ⟨cPos, "Cem", .yes⟩]
private def fullRelease : JointRelease := ⟨event, .entireJointMortgage,
  .waiver (stock.parcels.map (fun p => linkedWaiver p true)), .yes, coOwners⟩
private def removeOnlyB : JointRelease := ⟨event, .singleParcel bPos, .waiver [linkedWaiver bParcel false], .yes, []⟩
private def wholeDivision : ReleaseDivision := ⟨event.id, aClaim⟩
private def allottedA : MortgageDispositionAndExclusion.DividedAllocationEntry :=
  ⟨aClaim.id, groupId, aPos.parcel, aPos.mortgage, aClaim.owner, ⟨4000, 1, "EUR-Cent"⟩, moment 5 4, .yes, .yes⟩

private def exclusionRow (p : ParcelSecurity) (joint : Bool) : ParcelExclusion :=
  let m := p.security.mortgage
  let name := "Aufgebot " ++ m.id
  let registration := Observation.occurred (date 2010 5 7)
  let review := date 2028 4 4
  let clock : LongExclusion :=
    ⟨⟨name, secured p, m.owner, review, .yes, .yes⟩, ⟨"Letzter Eintrag " ++ m.id, m.id, m.land.id, opened, registration, .yes, .yes⟩,
      .noCalendarTerm .yes, ⟨m.id, [], .occurred review, .yes⟩, if joint then .wholeJointMortgage else .parcelOfJointMortgage⟩
  let ruling : ExclusionResolution :=
    ⟨"Beschluss " ++ m.id, name, m.id, m.land.id, "Amtsgericht", .tenYears, moment 3 12, moment 4 5, didAct,
      .yes, .yes, .yes, m.owner, .yes, .book .yes⟩
  ⟨clock, ruling, event.portion, .yes⟩
private def excludeAll : JointRelease := { fullRelease with path := .exclusion1170 (stock.parcels.map (fun p => exclusionRow p true)) }
private def excludeOnlyB : JointRelease := { removeOnlyB with path := .exclusion1170 [exclusionRow bParcel false] }
private def depositOnlyB : JointRelease :=
  let row := exclusionRow bParcel false
  { excludeOnlyB with path := .exclusion1170 [{ row with finalDecision := { row.finalDecision with route := .deposit } }] }

private def priority : ResidualPriorityCase := ⟨"Teilübergang J", aPart, bank, "Dario", didAct,
  .section1174, cents 2000, cents 3500, cents 6500, .yes, .yes, .yes, .yes⟩
private def challenged : AdversePursuit := ⟨priority.acquisitionId, aPos.mortgage, "Dario", bank, moment 5 4, .yes⟩
private def noClaim : MortgageLandUnion := ⟨"Vereinigung V", aPart, "Marta", didAct, .yes, .yes, .yes,
  .doesNotOwn .yes, .unknown⟩
private def alsoClaim : MortgageLandUnion := { noClaim with
  claimAtUnion := .alsoOwns .yes
  continuity := .uninterruptedThrough now .yes }
private def onceClaim : MortgageLandUnion := { alsoClaim with continuity := .ceased (moment 5 2) .yes }
private def terms : ClaimTermDossier := ⟨noClaim.id, loan,
  [.interestBearing true, .rate ⟨15, 2⟩, .paymentTime "31. März 2029", .notice "Drei Monate zum Quartalsende",
    .paymentPlace "Hamburg"], .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem transferToOwnerAndBothMergerDirectionsHaveOwnEvidence :
    has (ownerEquivalentRules ownerTransfer ownerRecourse)
      "1173-claim-transfer-owner-acquires-own-parcel-mortgage" aPos.mortgage = true ∧
    has (ownerEquivalentRules ownerTransfer ownerRecourse)
      "1173-claim-transfer-other-parcel-mortgage-passes-with-recourse" bPos.mortgage = true ∧
    has (ownerEquivalentRules ownerTransfer ownerRecourse)
      "1173-claim-transfer-other-parcel-mortgage-expires-outside-recourse" cPos.mortgage = true ∧
    has (ownerEquivalentRules ownerMerger ownerRecourse)
      "1173-merger-in-owner-owner-acquires-own-parcel-mortgage" aPos.mortgage = true ∧
    has (ownerEquivalentRules ownerCreditorMerge {})
      "1173-merger-in-owner-owner-acquires-own-parcel-mortgage" aPos.mortgage = true ∧
    statusOf (ownerEquivalentRules unresolvedTransfer ownerRecourse)
      "1173-claim-transfer-owner-acquires-own-parcel-mortgage" aPos.mortgage openBy = true ∧
    statusOf (ownerEquivalentRules ownerTransfer {})
      "1173-claim-transfer-other-parcel-mortgage-expires-outside-recourse" cPos.mortgage openBy = true ∧
    statusOf (ownerEquivalentRules simultaneousOwners ownerRecourse)
      "1173-claim-transfer-other-parcel-mortgage-expires-outside-recourse" bPos.mortgage openBy = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem soleRecourseRequiresExcludingEveryOtherParcelAndCreditsOnlyTheExactShare :
    has (debtorJointRules debtorPaid onlyB bPos)
      "1174-sole-recourse-parcel-mortgage-passes-to-debtor" bPos.mortgage = true ∧
    has (debtorJointRules debtorMerged onlyB bPos)
      "1174-mortgage-expires-on-other-joint-parcel-in-affected-slice" cPos.mortgage = true ∧
    statusOf (debtorJointRules debtorPaid twoRecourses bPos)
      "1174-sole-recourse-parcel-mortgage-passes-to-debtor" bPos.mortgage (fun b => b.guard.established false) = true ∧
    statusOf (debtorJointRules debtorPaid missingC bPos)
      "1174-sole-recourse-parcel-mortgage-passes-to-debtor" bPos.mortgage openBy = true ∧
    statusOf (debtorJointRules debtorPaid wrongTransaction bPos)
      "1174-sole-recourse-parcel-mortgage-passes-to-debtor" bPos.mortgage openBy = true ∧
    (debtorShareCreditRule debtorPaid onlyB bPos chargeCredit).supported = true ∧
    (debtorShareCreditRule debtorPaid onlyB bPos { chargeCredit with
      leftover := { remainingOwnerPortfolio with nominalSlice := cents 9000 } }).supported = false ∧
    (debtorShareCreditRule debtorPaid onlyB bPos creditForUnarisenCause).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fullWaiverAssignsJointlyAndSingleWaiverOnlyExtinguishesItsOwnParcel :
    has (jointReleaseRules fullRelease) "1175-effective-waiver-joint-ownership-assignment" groupId = true ∧
    has (releaseDivisionRules fullRelease wholeDivision) "1175-waiver-remnant-owners-may-claim-net-value-allotment" aPos.mortgage = true ∧
    ((wholeDivision.exactShare fullRelease).map (fun q => q.numerator == 10000000 && q.denominator == 2500)) = some true ∧
    has (releaseDivisionEntryRules fullRelease wholeDivision allottedA)
      "1175-waiver-remnant-owners-may-claim-net-value-allotment-effectuated" aPos.mortgage = true ∧
    statusOf (releaseDivisionEntryRules fullRelease wholeDivision { allottedA with entered := moment 4 5 })
      "1175-waiver-remnant-owners-may-claim-net-value-allotment-effectuated" aPos.mortgage
      (fun b => b.guard.established false) = true ∧
    has (jointReleaseRules removeOnlyB) "1175-effective-waiver-extinction-only-for-the-affected-parcel" bPos.mortgage = true ∧
    statusOf (jointReleaseRules removeOnlyB) "1175-effective-waiver-joint-ownership-assignment" groupId
      (fun b => b.guard.established false) = true ∧
    statusOf (jointReleaseRules { fullRelease with path := .waiver [linkedWaiver aParcel true] })
      "1175-effective-waiver-joint-ownership-assignment" groupId openBy = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem onlyThe1170RouteMatchesJointExclusionEffects :
    has (jointReleaseRules excludeAll) "1175-1170-final-exclusion-joint-ownership-assignment" groupId = true ∧
    has (jointReleaseRules excludeOnlyB) "1175-1170-final-exclusion-extinction-only-for-the-affected-parcel" bPos.mortgage = true ∧
    statusOf (jointReleaseRules depositOnlyB) "1175-1170-final-exclusion-extinction-only-for-the-affected-parcel" bPos.mortgage
      (fun b => b.guard.established false) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem residualPriorityProtectsExistingCreditorsSliceWithoutAssumingDetriment :
    (residualPriorityRule priority).supported = true ∧
    (adversePursuitRule priority challenged).supported = true ∧
    openBy (adversePursuitRule priority { challenged with legallyImpedesThisProtectedSlice := .unknown }) = true ∧
    (adversePursuitRule priority { challenged with legallyImpedesThisProtectedSlice := .no }).guard.established false = true ∧
    (residualPriorityRule { priority with entireAffectedSlice := cents 10000, retainsByCreditor := cents 0 }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem conversionPreservesTermsButClaimOwnershipKeepsAHypothecDuringUnion :
    (ownerChargeConversionRule noClaim).supported = true ∧
    has (retainedTermRules noClaim terms) "1177-specified-claim-term-continues-for-the-land-charge" (aPos.mortgage ++ ", Zinssatz") = true ∧
    (ownerChargeConversionRule alsoClaim).guard.established false = true ∧
    has (ownerChargeRegimeRules alsoClaim) "1177-owner-land-charge-regime-active-at-review" aPos.mortgage = true ∧
    has (ownerChargeRegimeRules onceClaim) "1177-owner-land-charge-regime-applies-at-union-with-secured-claim" aPos.mortgage = true ∧
    statusOf (ownerChargeRegimeRules onceClaim) "1177-owner-land-charge-regime-active-at-review" aPos.mortgage
      (fun b => b.guard.established false) = true ∧
    openBy (ownerChargeConversionRule { noClaim with claimAtUnion := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HK-" ++ id, description, findings, asOf := now.tick? }

def package : Package where
  id := "joint-mortgage-effects-and-owner-charge"
  title := "Gesamthypothek, Teilübergang und Eigentümergrundschuld"
  cases := [
    demo "1173-CLAIM-TRANSFER-TO-OWNER"
      "Die alte Gläubigerin überträgt das gesicherte Gläubigerrecht auf die Eigentümerin von A. Der Ersatz gegen den Eigentümer von B ist auf 4.000 Cent begrenzt. Für C ist Ersatz ausgeschlossen."
      (ownerEquivalentRules ownerTransfer ownerRecourse),
    demo "1173-TRANSFER-TIME-DOES-NOT-MATCH"
      "Der tatsächlich zugeordnete Forderungsübergang erfolgt erst am 10. April, während die Auswertung den Vorgang am 6. April betreffen soll."
      (ownerEquivalentRules laterTransfer ownerRecourse),
    demo "1173-TRANSFER-LEGAL-EFFECT-OPEN"
      "Die Wirksamkeit des eigenen Forderungsübergangs ist offen."
      (ownerEquivalentRules unresolvedTransfer ownerRecourse),
    demo "1173-MERGER-IN-OWNER-AS-PRIOR-DEBTOR"
      "Marta war Grundstückseigentümerin und persönliche Schuldnerin. Forderung und Schuld vereinigen sich im für diesen Weg maßgeblichen Vorgang in ihrer Person."
      (ownerEquivalentRules ownerMerger ownerRecourse),
    demo "1173-MERGER-IN-OWNER-AS-PRIOR-CREDITOR"
      "Die bisherige Gläubigerin ist Eigentümerin von A und übernimmt im einschlägigen Vorgang auch die persönliche Schuld."
      (ownerEquivalentRules ownerCreditorMerge {}),
    demo "1173-OWN-PARCEL-ESTABLISHED-OTHER-RECOURSE-OPEN"
      "Der Anspruchsübergang an die Eigentümerin ist belegt. Für die anderen belegten Grundstücke fehlen die Feststellungen zu den Ersatzrechten."
      (ownerEquivalentRules ownerTransfer {}),
    demo "1173-TRANSFEREE-OWNERSHIP-OPEN"
      "Die benannte Erwerberin erhält die Forderung. Ihre Eigentümerstellung für das angegebene Grundstück bleibt offen."
      (ownerEquivalentRules { ownerTransfer with ownsAtEvent := .unknown } ownerRecourse),
    demo "1173-OTHER-PARCEL-SAME-OWNER"
      "Marta ist im Ausgangsbestand auch Eigentümerin von B. Der für A belegte Erwerbsbefund trägt die Nebenfolge für B erst nach eigener Prüfung dieser Mehrfachrolle."
      (ownerEquivalentRules simultaneousOwners ownerRecourse),
    demo "1174-PAYMENT-RECOURSE-ONLY-FROM-ONE-PREDECESSOR"
      "Dario befriedigt die Gläubigerin. Ersatz ist ausschließlich gegenüber der Rechtsvorgängerin des Eigentümers von B belegt."
      (debtorJointRules debtorPaid onlyB bPos),
    demo "1174-DEBTOR-MERGER"
      "Beim persönlichen Schuldner vereinigen sich die Forderung und die zugehörige Schuld. Nur für B ist ein einschlägiger Ersatzanspruch belegt."
      (debtorJointRules debtorMerged onlyB bPos),
    demo "1174-TWO-RECOURSE-PARCELS"
      "Sowohl für B als auch C ist ein einschlägiger Ersatzanspruch belegt. § 1174 Absatz 1 knüpft hier an einen Anspruch für nur ein Grundstück an."
      (debtorJointRules debtorPaid twoRecourses bPos),
    demo "1174-UNEXAMINED-THIRD-PARCEL"
      "Im vollständigen Grundstücksverzeichnis steht C. Seine Ersatzlage ist noch nicht geprüft."
      (debtorJointRules debtorPaid missingC bPos),
    demo "1174-UNRELATED-NO-RECOURSE"
      "Für C ist nur der Befund zu einer anderen Zahlung erfasst. Der einschlägige Befund für diesen Vorgang bleibt offen."
      (debtorJointRules debtorPaid wrongTransaction bPos),
    demo "1174-PORTFOLIO-GAPS"
      "Die Ersatzlagen der erfassten Grundstücke sind ermittelt. Es ist aber ungeklärt, ob sie den gesamten betroffenen Bestand bilden."
      (debtorJointRules { debtorPaid with event := { event with prior := { stock with parcelsComplete := .no } } } onlyB bPos),
    demo "1174-CREDIT-AGAINST-STATUTORY-REMAINDER"
      "Aus 10.000 Cent Befriedigung gehen 4.000 Cent im Rückgriff auf Dario über. Die nach § 1172 gebührende Quote des von der Anrechnung betroffenen Eigentümers bezieht sich auf den nachgewiesenen verbleibenden Gesamtausschnitt von 6.000 Cent."
      [debtorShareCreditRule debtorPaid onlyB bPos chargeCredit],
    demo "1174-INCORRECT-LEFTOVER-AMOUNT"
      "Für die gesetzliche Anrechnung wird ein Rest von 9.000 Cent angegeben. Der Vorgang stützt die Zuordnung dieses abweichenden Betrags nicht."
      [debtorShareCreditRule debtorPaid onlyB bPos { chargeCredit with
        leftover := { remainingOwnerPortfolio with nominalSlice := cents 9000 } }],
    demo "1174-INCORRECT-UNARISEN-CAUSE"
      "Der Anrechnungsrest ist als Sicherheit einer nie entstandenen Forderung eingegeben, obwohl der betrachtete Vorgang die zuvor bestehende Forderung betraf."
      [debtorShareCreditRule debtorPaid onlyB bPos creditForUnarisenCause],
    demo "1174-LEFTOVER-VALUATION-OPEN"
      "Der Ausgleich betrifft dieselbe Eigentümerstellung. Der rechtlich relevante Grundstückswert von C ist noch offen."
      [debtorShareCreditRule debtorPaid onlyB bPos { chargeCredit with computation := { bClaim with values := [va, vb] } }],
    demo "1175-VALID-WAIVER-ACROSS-ALL-PARCELS"
      "Die Eintragungsbelege gehören zu einem rechtswirksamen Verzicht auf den gesamten Verband. Die Eigentümer bei Wirksamkeit sind für alle betroffenen Grundstücke bestimmt."
      (jointReleaseRules fullRelease),
    demo "1175-NET-VALUE-DEMAND-AND-SEPARATE-ENTRY"
      "Grundstück A weist 1.000 Cent von insgesamt 2.500 Cent Nettowert auf. Nach der gemeinschaftlichen Zuordnung wird die Zuteilung auf A mit 4.000 Cent gesondert wirksam eingetragen."
      (jointReleaseRules fullRelease ++ releaseDivisionRules fullRelease wholeDivision ++ releaseDivisionEntryRules fullRelease wholeDivision allottedA),
    demo "1175-PREMATURE-DIVISION-ENTRY"
      "Die ausdrücklich auf diesen Verzicht gestützte Verteilung soll schon einen Tag vor dem rechtlich wirksamen Verzicht vollzogen sein."
      (releaseDivisionEntryRules fullRelease wholeDivision { allottedA with entered := moment 4 5 }),
    demo "1175-OTHER-QUOTA-AGREED"
      "Die gemeinschaftliche Zuordnung ist belegt. Für die Verteilung wurde eine rechtlich wirksame abweichende Vereinbarung getroffen."
      (jointReleaseRules fullRelease ++ releaseDivisionRules fullRelease { wholeDivision with
        computation := { aClaim with noDifferentAgreement := .no } }),
    demo "1175-SINGLE-PARCEL-WAIVER"
      "Wirksamer Verzicht ausschließlich für B. Es fehlt ein Verzicht für den gesamten Grundstücksverband."
      (jointReleaseRules removeOnlyB),
    demo "1175-FULL-WAIVER-REGISTRY-ROW-MISSING"
      "Verzicht für die gesamte Hypothek ist angegeben. Ein Vollzugsbeleg liegt für A vor, die übrigen sind offen."
      (jointReleaseRules { fullRelease with path := .waiver [linkedWaiver aParcel true] }),
    demo "1175-WHOLE-OWNERSHIP-AT-EFFECT-OPEN"
      "Alle Verzichtseinträge sind zugeordnet. Die beim Wirksamwerden berechtigte Person von C ist noch ungeklärt."
      (jointReleaseRules { fullRelease with allocationOwners := [⟨aPos, "Marta", .yes⟩, ⟨bPos, "Piet", .yes⟩] }),
    demo "1175-1170-EXCLUSION-ACROSS-ALL-PARCELS"
      "Der Ausschluss nach § 1170 erfasst den gesamten Verband. Alle Rechtskraftbelege gehören zum selben Zeitpunkt und Umfang."
      (jointReleaseRules excludeAll ++ releaseDivisionRules excludeAll wholeDivision),
    demo "1175-1170-SINGLE-PARCEL-EXCLUSION"
      "Die wirksame Ausschließung nach § 1170 betrifft ausschließlich B."
      (jointReleaseRules excludeOnlyB),
    demo "1175-OTHER-EXCLUSION-ROUTE"
      "Für B wird ein Beschluss aus dem Hinterlegungsweg nach § 1171 angegeben. Die Auswertung nach § 1175 Absatz 2 prüft den bezeichneten § 1170-Weg."
      (jointReleaseRules depositOnlyB),
    demo "1176-RESIDUAL-CREDITOR-PROTECTED"
      "Von 10.000 Cent Gesamtumfang erfasst der Vorgang 3.500 Cent, davon fallen 2.000 Cent an Dario. Der bisherige Gläubiger behält 6.500 Cent."
      [residualPriorityRule priority],
    demo "1176-ADVERSE-PURSUIT-ESTABLISHED"
      "Dario macht gerade diesen Ausschnitt geltend. Der Nachteil im verbleibenden Haftungsbetrag der Bank ist positiv festgestellt."
      [residualPriorityRule priority, adversePursuitRule priority challenged],
    demo "1176-ADVERSE-PURSUIT-OPEN"
      "Der gesetzlich geschützte Rest und der Geltendmachungsvorgang sind belegt. Die Folgen für die Resthypothek sind ungeklärt."
      [residualPriorityRule priority, adversePursuitRule priority { challenged with legallyImpedesThisProtectedSlice := .unknown }],
    demo "1176-PURSUIT-NOT-DETRIMENTAL"
      "Der Nachteil der konkret geprüften Geltendmachung für die Resthypothek ist ausdrücklich ausgeschlossen."
      [residualPriorityRule priority, adversePursuitRule priority { challenged with legallyImpedesThisProtectedSlice := .no }],
    demo "1176-NO-REMAINING-CREDITOR-SLICE"
      "Die gesamte bisherige Hypothek war vom Vorgang erfasst. Dem bisherigen Gläubiger bleibt kein Hypothekenanteil."
      [residualPriorityRule { priority with entireAffectedSlice := cents 10000, retainsByCreditor := cents 0 }],
    demo "1177-CONVERSION-WITHOUT-CLAIM-AND-TERMS"
      "Eigentum und Hypothek vereinigen sich bei Marta. Die Forderung steht ihr beim Ereignis nicht zu. Die vorherigen fünf Forderungsbestimmungen sind zugeordnet."
      (ownerChargeConversionRule noClaim :: ownerChargeRegimeRules noClaim ++ retainedTermRules noClaim terms),
    demo "1177-CLAIM-OWNERSHIP-OPEN"
      "Eigentum und Hypothek vereinigen sich. Die Inhaberschaft an der genau zugehörigen Forderung bleibt ungeklärt."
      (let union := { noClaim with claimAtUnion := .unknown }; ownerChargeConversionRule union :: ownerChargeRegimeRules union),
    demo "1177-OWNER-ALSO-HOLDS-CLAIM"
      "Marta hält bei der Vereinigung auch die Forderung und behält alle Positionen durchgehend bis zur Prüfung."
      (ownerChargeConversionRule alsoClaim :: ownerChargeRegimeRules alsoClaim),
    demo "1177-UNION-ENDED-BEFORE-REVIEW"
      "Bei der Vereinigung steht der Eigentümerin auch die Forderung zu. Die nachgewiesene Vereinigung endet am 2. Mai vor der späteren Prüfung."
      (ownerChargeConversionRule onceClaim :: ownerChargeRegimeRules onceClaim),
    demo "1177-UNKNOWN-PAYMENT-PLACE"
      "Die Umwandlung ist festgestellt. Nur der für die Forderung bestimmte Zahlungsort ist offen."
      (retainedTermRules noClaim { terms with terms := [.unknown .placeOfPayment] }),
    demo "1177-TERMS-FOR-OTHER-LOAN"
      "Die tatsächlichen Bedingungen gehören zu einer fremden Darlehensforderung. Der gesetzliche Fortgeltungssatz bleibt auswertbar."
      (retainedTermRules noClaim { terms with claim := "Gesonderte Forderung" }),
    demo "1177-TWO-COMPETING-RATES"
      "Zwei abweichende Sätze sind für dieselbe Forderungsbestimmung angegeben. Die konkreten Wirkungen bleiben mangels gesicherter Feststellung offen."
      (retainedTermRules noClaim { terms with terms := [.rate ⟨15, 2⟩, .rate ⟨7, 1⟩] })
  ]

end GermanLegalLean.BGB.JointMortgageEffectsAndOwnerCharge
