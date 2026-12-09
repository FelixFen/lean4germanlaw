import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceProtection

namespace GermanLegalLean.BGB.SuccessiveInheritanceExemptions

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link Matter)
open SuccessiveInheritanceAssets (Estate Asset AssetKind)

private def produceId := "bgb.2133.1.irregular-or-necessitated-excess-fruits"
private def benefitsId := "bgb.2133.1.value-only-to-extent-of-loss-of-usufructuary-benefits"
private def restorationId := "bgb.2133.1.value-reserved-for-proper-restoration"
private def ownUseId := "bgb.2134.1.value-replacement-after-personal-use"
private def additionalFaultId := "bgb.2134.2.further-fault-based-liability-preserved"
private def leaseId := "bgb.2135.1.corresponding-lease-effects-at-successive-fall"
private def explicitId := "bgb.2136.1.testator-may-exempt-from-enumerated-provisions"
private def remainId := "bgb.2137.1.1.remainder-appointment-implies-all-statutory-exemptions"
private def freeId := "bgb.2137.2.1.free-disposition-implies-exemptions-in-doubt"
private def remainReturnId := "bgb.2138.1.1.surrender-limited-to-assets-remaining-with-initial-heir"
private def reimburseBarId := "bgb.2138.1.2.no-expense-reimbursement-where-limitation-causes-no-surrender"
private def giftLiabilityId := "bgb.2138.2.1.damages-for-disposition-contrary-to-gift-restriction"
private def deliberateLiabilityId := "bgb.2138.2.1.damages-for-intentionally-disadvantaging-reduction"
private def ordinaryLeaseRef := "bgb.1056.1.1.corresponding-lease-continuation"
private def noticeRightRef := "bgb.1056.2.1.owner-statutory-notice"
private def renunciationRef := "bgb.1056.2.2.defer-notice-after-renunciation"
private def tenantRequestRef := "bgb.1056.3.1.tenant-demand-to-declare"
private def responsePeriodRef := "bgb.1056.3.2.notice-before-deadline"

private def statement (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) (value : Evidence := .unknown) : Guard :=
  statement label (if value == .disputed then .disputed else .unknown) refs
private def ordered (beforeAt afterAt : Option Tick) (strict : Bool) (label : String) (refs : List String) : Guard :=
  match beforeAt, afterAt with
  | some early, some late => if strict && early == late then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
      else .check s!"{label}, t={early}, t={late}" (if strict then early < late else early ≤ late)
  | _, _ => gap label refs
private def branch (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

private def factValue (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def reconcile (provided derived : Evidence) : Evidence := match provided, derived with
  | .unknown, e | e, .unknown => e
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .disputed

private def sameEstateScope (a b : Estate) : Bool :=
  a.position.sameAssessment b.position && a.holder == b.holder && a.fall == b.fall &&
    a.matter.gift.will.review.caseId == b.matter.gift.will.review.caseId &&
    a.matter.gift.will.executed.time == b.matter.gift.will.executed.time

inductive Provision where
  | property2113One | capital2114 | deposit2116 | registration2117 | note2118 | investment2119
  | management2123 | information2127 | security2128 | withdrawal2129 | surrender2130
  | care2131 | fruits2133 | value2134
  | gifts2113Two | wear2132 | lease2135 | liability2138 | other (id : String)
  deriving Repr, BEq

def Provision.exemptable : Provision → Bool
  | .gifts2113Two | .wear2132 | .lease2135 | .liability2138 | .other _ => false
  | _ => true

def Provision.label : Provision → String
  | .property2113One => "§ 2113 Absatz 1"
  | .capital2114 => "§ 2114"
  | .deposit2116 => "§ 2116"
  | .registration2117 => "§ 2117"
  | .note2118 => "§ 2118"
  | .investment2119 => "§ 2119"
  | .management2123 => "§ 2123"
  | .information2127 => "§ 2127"
  | .security2128 => "§ 2128"
  | .withdrawal2129 => "§ 2129"
  | .surrender2130 => "§ 2130"
  | .care2131 => "§ 2131"
  | .fruits2133 => "§ 2133"
  | .value2134 => "§ 2134"
  | .gifts2113Two => "§ 2113 Absatz 2"
  | .wear2132 => "§ 2132"
  | .lease2135 => "§ 2135"
  | .liability2138 => "§ 2138"
  | .other id => id

namespace Exemptions

inductive Extent where
  | entireProvision | exactSubject (id : String)
  deriving Repr, BEq

structure Grant where
  provision : Provision
  extent : Extent
  validForThisExtent : Evidence := .unknown
  deriving Repr

def Grant.applies (g : Grant) (rule : Provision) (subject : String) : Bool :=
  g.provision == rule && match g.extent with
  | .entireProvision => true
  | .exactSubject id => !id.isEmpty && id == subject

structure Instruction where
  link : Link
  id : String
  testator : String
  initial : String
  successor : String
  issued : Observed := {}
  validAndLegallyAppliesToThisInheritance : Evidence := .unknown
  explicit : List Grant := []
  explicitDossierComplete : Evidence := .unknown
  remainderAppointment : Evidence := .unknown
  freeDispositionClause : Evidence := .unknown
  interpretiveDoubt : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  instruction : Instruction
  deriving Repr

def Facts.origin (f : Facts) : Guard :=
  let r := f.instruction
  let e := f.estate
  let m := e.matter
  let refs := [explicitId, remainId, freeId]
  .all [e.position.identified refs, e.position.firstIs e.holder refs,
    .check "Befreiungsanordnung ist derselben wirksamen Nachlassposition und den bezeichneten Beteiligten zugeordnet"
      (r.link == m.link && r.testator == m.gift.will.testator && r.initial == e.holder && r.successor == e.position.nominee &&
        !r.id.isEmpty && r.issued.time.isSome && r.issued.time == m.gift.will.executed.time),
    r.issued.byTime "Testamentarischer Erklärungsakt ist datiert" e.position.asOf refs,
    ordered r.issued.time (some m.gift.deathAt) true "Die bezeichnete Anordnung stammt vom Erblasser vor dem ursprünglichen Erbfall" refs,
    statement "Anordnung ist für genau diese Vor- und Nacherbenstellung wirksam und rechtlich einschlägig"
      r.validAndLegallyAppliesToThisInheritance refs]

def Facts.remainderDeclaration (f : Facts) : Guard :=
  statement "Derselbe Nacherbe ist für dasjenige eingesetzt, was von der Erbschaft beim Nacherbfall übrig sein wird"
    f.instruction.remainderAppointment [remainId]

def Facts.freedomInDoubt (f : Facts) : Guard := .all [
  statement "Der Erblasser bestimmt das Recht des Vorerben zur freien Verfügung über diesen Nachlassausschnitt"
    f.instruction.freeDispositionClause [freeId],
  statement "Die Auslegung ergibt für diese Anordnung den gesetzlichen Zweifelsfall"
    f.instruction.interpretiveDoubt [freeId]]

def Facts.impliedContent (f : Facts) : Guard := .any [f.remainderDeclaration, f.freedomInDoubt]

def Facts.implied (f : Facts) : Guard := .all [f.origin, f.impliedContent]

def Facts.expressContent (f : Facts) (rule : Provision) (subject : String) : Guard :=
  let refs := [explicitId]
  let matching := f.instruction.explicit.filter (·.applies rule subject)
  let grants : Guard := .any (matching.map (fun g => statement "Die Anordnung befreit ausdrücklich von der konkret bezeichneten Beschränkung in diesem Umfang"
    g.validForThisExtent refs))
  if matching.any (·.validForThisExtent == .yes) && matching.any (·.validForThisExtent == .no) then
    statement "Rechtlich zugeordnete Feststellungen zur ausdrücklichen Befreiung widersprechen sich" .disputed refs
  else if grants.established then grants
  else if f.instruction.explicitDossierComplete == .yes then
    if matching.isEmpty then .deny (statement "Vollständig geprüfte Anordnung enthält für diese Regel und diesen Umfang keine ausdrückliche Befreiung" .yes refs)
    else grants
  else .any [grants, gap "Ausdrückliche Anordnungen sind für diesen Umfang vollständig erschlossen" refs f.instruction.explicitDossierComplete]

def Facts.boundAt (f : Facts) (subject : String) (t : Tick) : Guard := .all [f.origin,
  .check "Rechtsfragen, Erblasserwille und betroffener Umfang sind für den maßgeblichen Zeitpunkt konkret bezeichnet"
    (!subject.isEmpty && f.estate.matter.gift.deathAt ≤ t && t ≤ f.estate.position.asOf)]

def Facts.applies (f : Facts) (rule : Provision) (subject : String) (t : Tick) : Guard :=
  let refs := [explicitId, remainId, freeId]
  if !rule.exemptable then .deny (statement "Der Wortlaut des § 2136 erfasst diese Vorschrift nicht als befreiungsfähig" .yes refs)
  else
    let bound := f.boundAt subject t
    if bound.established then
      .all [bound, .any [f.expressContent rule subject, f.impliedContent]]
    else .all [.any [bound, gap "Diese Befreiungsakte ist zur Beurteilung der konkreten Regelwirkung hinreichend zugeordnet" refs],
      gap "Vollständig ausgewertete Befreiung für die bezeichnete Regel und ihren Umfang liegt vor" refs]

theorem no_exemption_outside_the_statutory_catalog (f : Facts) (rule : Provision) (subject : String) (t : Tick)
    (outside : rule.exemptable = false) : (f.applies rule subject t).Holds false := by
  simp [Facts.applies, outside, Guard.deny, Guard.Holds, statement, Guard.fact]

def Facts.sameEstate (f : Facts) (e : Estate) : Bool :=
  sameEstateScope f.estate e

def Facts.scopedEvidence (f : Facts) (e : Estate) (rule : Provision) (subject : String) (t : Option Tick) : Evidence :=
  if !f.sameEstate e then .unknown else
  match t with | some t => factValue (f.applies rule subject t) | none => .unknown

structure Query where
  provision : Provision
  subject : String
  atTime : Tick
  deriving Repr

def Facts.findings (f : Facts) (query : Query) : List (Branch String) :=
  let route := query.provision
  let id := query.subject
  let atTime := query.atTime
  let linked := f.boundAt id atTime
  let note := "In diesem Erkenntnisausschnitt greift die Befreiung bei " ++ route.label ++ "."
  [branch "2136-express-grant-covers-only-statutory-and-matching-scope" id note
     [explicitId] (.all [linked, .check "Die Beschränkung ist im Katalog des § 2136 bezeichnet" route.exemptable,
       f.expressContent route id]) (some atTime),
   branch "2137-remainder-appointment-triggers-all-listed-exemptions" id
     "Die tatsächliche Restnachlasseinsetzung bewirkt im geprüften Ausschnitt die gesetzliche Befreiung von den in § 2136 bezeichneten Vorschriften."
     [remainId, explicitId] (.all [linked, f.remainderDeclaration, .check "Regel gehört zum abschließenden gesetzlichen Befreiungsumfang" route.exemptable]) (some atTime),
   branch "2137-free-disposition-clause-in-doubt-triggers-listed-exemptions" id
     "Im gefundenen Auslegungszweifel bewirkt die freie Verfügungsanordnung für die bezeichneten Vorschriften die gesetzliche Befreiung."
     [freeId, explicitId] (.all [linked, f.freedomInDoubt, .check "Regel gehört zum abschließenden gesetzlichen Befreiungsumfang" route.exemptable]) (some atTime),
   branch "2136-2137-effect-of-exemption-for-exact-rule-and-scope" id note
     [explicitId, remainId, freeId] (f.applies route id atTime) (some atTime)]

end Exemptions

namespace EarlierRules

open SuccessiveInheritanceAssets (Exemption ExemptionArea)

private def propertyExemption (r : Option Exemption) (e : Estate) (area : ExemptionArea)
    (id : String) (t : Option Tick) (derived : Evidence) : Option Exemption :=
  if t.isNone || derived == .unknown then r else
    let prior := r.filter (fun x => x.link == e.matter.link && x.holder == e.holder && x.area == area && x.affectedId == id && x.coversAt == t)
    some ⟨e.matter.link, e.holder, area, id, t, reconcile (prior.map (·.legallyExempted) |>.getD .unknown) derived⟩

private def administrationRelease (r : Option SuccessiveInheritanceAdministration.Release)
    (e : Estate) (area : SuccessiveInheritanceAdministration.ReleaseArea) (id : String) (t : Tick)
    (derived : Evidence) : Option SuccessiveInheritanceAdministration.Release :=
  if derived == .unknown then r else
    let prior := r.filter (fun x => x.link == e.matter.link && x.initial == e.holder && x.area == area && x.subject == id && x.atTime == t)
    some ⟨e.matter.link, e.holder, area, id, t, reconcile (prior.map (·.established) |>.getD .unknown) derived⟩

private def protectionExemption (r : Option SuccessiveInheritanceProtection.Exemption)
    (e : Estate) (area : SuccessiveInheritanceProtection.ExemptionArea) (id : String) (t : Tick)
    (derived : Evidence) : Option SuccessiveInheritanceProtection.Exemption :=
  if derived == .unknown then r else
    let prior := r.filter (fun x => x.link == e.matter.link && x.actor == e.holder && x.area == area && x.subject == id && x.atTime == t)
    some ⟨e.matter.link, e.holder, area, id, t, reconcile (prior.map (·.established) |>.getD .unknown) derived⟩

def disposition (f : Exemptions.Facts) (d : SuccessiveInheritanceAssets.Disposition.Facts) :
    SuccessiveInheritanceAssets.Disposition.Facts :=
  let s := d.scope
  let t := s.performed.time
  { d with
    registeredExemption := propertyExemption d.registeredExemption s.estate .registeredProperty s.action t
      (f.scopedEvidence s.estate .property2113One s.action t)
    capitalExemption := propertyExemption d.capitalExemption s.estate .capitalAdministration s.action t
      (f.scopedEvidence s.estate .capital2114 s.action t) }

def capital (f : Exemptions.Facts) (d : SuccessiveInheritanceAssets.SecuredCapital.Facts) :
    SuccessiveInheritanceAssets.SecuredCapital.Facts :=
  let t := d.made.time
  { d with
    exemption := propertyExemption d.exemption d.estate .capitalAdministration d.request t
      (f.scopedEvidence d.estate .capital2114 d.request t) }

def papers (f : Exemptions.Facts) (d : SuccessiveInheritanceAssets.Custody.Facts) :
    SuccessiveInheritanceAssets.Custody.Facts :=
  let id := d.paper.asset.id
  let t := some d.assessmentAt
  let deposit := f.scopedEvidence d.estate .deposit2116 id t
  let register := f.scopedEvidence d.estate .registration2117 id t
  if deposit == register then { d with exemption := propertyExemption d.exemption d.estate .paperCustody id t deposit }
  else
    let prior := d.exemption.filter (fun x => x.link == d.estate.matter.link && x.holder == d.estate.holder &&
      x.area == .paperCustody && x.affectedId == id && x.coversAt == t)
    let e := prior.map (·.legallyExempted) |>.getD .unknown
    let compatible := (deposit == .unknown || deposit == e) && (register == .unknown || register == e)
    if compatible then d else
      { d with exemption := some ⟨d.estate.matter.link, d.estate.holder, .paperCustody, id, t,
          if e == .unknown && deposit != .disputed && register != .disputed then .unknown else .disputed⟩ }

def publicBookDebt (f : Exemptions.Facts) (d : SuccessiveInheritanceAdministration.BookDebt.Facts) :
    SuccessiveInheritanceAdministration.BookDebt.Facts :=
  let id := d.debt.id
  { d with
    exemption := administrationRelease d.exemption d.estate .preexistingPublicDebt id d.atTime
      (f.scopedEvidence d.estate .note2118 id (some d.atTime)) }

def investment (f : Exemptions.Facts) (d : SuccessiveInheritanceAdministration.Investment.Facts) :
    SuccessiveInheritanceAdministration.Investment.Facts :=
  { d with
    release := administrationRelease d.release d.estate .lastingInvestment d.decision d.consideredAt
      (f.scopedEvidence d.estate .investment2119 d.decision (some d.consideredAt)) }

def managementPlan (f : Exemptions.Facts) (d : SuccessiveInheritanceAdministration.ManagementPlan.Facts) :
    SuccessiveInheritanceAdministration.ManagementPlan.Facts :=
  { d with
    release := administrationRelease d.release d.estate .managementPlan d.work d.asOf
      (f.scopedEvidence d.estate .management2123 d.work (some d.asOf)) }

def information (f : Exemptions.Facts) (d : SuccessiveInheritanceProtection.Information.Facts) :
    SuccessiveInheritanceProtection.Information.Facts :=
  { d with
    exemption := protectionExemption d.exemption d.estate .information d.key.id d.atTime
      (f.scopedEvidence d.estate .information2127 d.key.id (some d.atTime)) }

def security (f : Exemptions.Facts) (d : SuccessiveInheritanceProtection.Security.Concern) :
    SuccessiveInheritanceProtection.Security.Concern :=
  { d with
    exemption := protectionExemption d.exemption d.estate .securityAndAdministration d.key.id d.atTime
      (f.scopedEvidence d.estate .security2128 d.key.id (some d.atTime)) }

def prospectiveWithdrawalEffect (f : Exemptions.Facts) (d : SuccessiveInheritanceProtection.Security.Proceedings)
    (t : Tick) : Guard :=
  .all [d.mayOrderAt t, .deny (statement "Eine testamentarische Befreiung umfasst die Entziehung der Verwaltung für dieses Verfahren"
    (f.scopedEvidence d.estate .withdrawal2129 d.key.id (some t)) [explicitId])]

def accounting (f : Exemptions.Facts) (d : SuccessiveInheritanceProtection.Surrender.Accounting) :
    SuccessiveInheritanceProtection.Surrender.Accounting :=
  { d with
    exemption := protectionExemption d.exemption d.estate .accounting d.key.id d.asOf
      (f.scopedEvidence d.estate .surrender2130 d.key.id (some d.asOf)) }

def care (f : Exemptions.Facts) (d : SuccessiveInheritanceProtection.ManagementCare.Facts) :
    SuccessiveInheritanceProtection.ManagementCare.Facts :=
  match d.handled.time with
  | some t => { d with
    exemption := protectionExemption d.exemption d.estate .managementCare d.subject.id t
      (f.scopedEvidence d.estate .care2131 d.subject.id (some t)) }
  | none => d

end EarlierRules

namespace Fruit

inductive Basis where
  | fruitOfThing (verified : Evidence)
  | fruitOfRight (verified : Evidence)
  | fruitGrantedByLegalRelation (verified : Evidence)
  | other | unclear | disputed
  deriving Repr

def Basis.qualifies (b : Basis) : Guard := match b with
  | .fruitOfThing e => statement "Frucht stammt der Bestimmung gemäß von dieser Sache" e ["bgb.99.1.1.fruits-of-thing"]
  | .fruitOfRight e => statement "Frucht ist der bestimmungsgemäße Ertrag des bezeichneten Rechts"
      e ["bgb.99.2.1.fruits-of-right"]
  | .fruitGrantedByLegalRelation e => statement "Die Sache oder das Recht gewährt den bezeichneten Ertrag vermöge des zugeordneten Rechtsverhältnisses"
      e ["bgb.99.3.1.fruits-of-relationship"]
  | .other => .bottom
  | .unclear => gap "Erzeugnis oder Ertrag ist als Frucht im gesetzlichen Sinne eingeordnet" [produceId]
  | .disputed => statement "Rechtsnatur des Ertrags als Frucht ist streitig" .disputed [produceId]

inductive Harvest where
  | contraryToOrderlyEconomy (verified : Evidence)
  | excessNecessitatedByEvent (event : SuccessiveInheritance.Event) (eventAttributedToThisAsset : Evidence)
      (needAndCausation : Evidence)
  | ordinary | unclear | disputed
  deriving Repr

structure Slice where
  id : String
  value : Nat
  allocationOfThisFruitValue : Evidence := .unknown
  reducesBenefitsOwedToHolder : Evidence := .unknown
  neededForRestoringUnderOrderlyEconomy : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  root : Asset
  harvestId : String
  pulled : Observed
  effectOfHarvestAssignedToHolder : Evidence := .unknown
  fruit : Basis := .unclear
  classification : Harvest := .unclear
  overallValue : Option Nat := none
  extent : Slice
  release : Option Exemptions.Facts := none
  deriving Repr

def Facts.qualifyingHarvest (f : Facts) : Guard :=
  let refs := [produceId]
  .all [f.estate.stage f.pulled refs, f.root.membership f.estate.matter f.pulled.time refs,
    .check "Ertragsentnahme ist individuell bezeichnet" !f.harvestId.isEmpty,
    statement "Der Vorerbe hat die konkret bezeichneten Früchte tatsächlich gezogen" f.effectOfHarvestAssignedToHolder refs,
    f.fruit.qualifies,
    match f.classification with
    | .contraryToOrderlyEconomy e => statement "Die konkrete Fruchtentnahme widerspricht den Regeln ordnungsmäßiger Wirtschaft" e refs
    | .excessNecessitatedByEvent event applies necessary => .all [
        event.bound f.estate.matter event.person event.id "Sonderereignis, auf dem die übermäßige Entnahme beruht, ist tatsächlich festgestellt" refs,
        statement "Das besondere Ereignis betrifft genau die bezeichnete Sache oder das Rechtsverhältnis im geprüften Ausschnitt" applies refs,
        ordered event.observed.time f.pulled.time true "Das wirtschaftlich erhebliche Ereignis liegt vor dem bezeichneten Fruchtbezug" refs,
        statement "Genau durch dieses besondere Ereignis ist der zugeordnete übermäßige Fruchtbezug notwendig geworden"
          necessary refs]
    | .ordinary => .bottom
    | .unclear => gap "Ordnungswidrigkeit oder notwendiger Übermaßbezug aufgrund eines besonderen Ereignisses ist geklärt" refs
    | .disputed => statement "Erhebliche Art des Fruchtbezugs ist streitig" .disputed refs]

def Facts.isBoundByRule (f : Facts) : Guard := .all [f.qualifyingHarvest,
  match f.release, f.pulled.time with
  | some r, some t => if r.sameEstate f.estate then .deny (r.applies .fruits2133 f.harvestId t)
      else gap "Eine mögliche Befreiungsanordnung ist für genau diese Erbenstellung festgestellt" [explicitId, produceId]
  | _, _ => gap "Eine mögliche testamentarische Befreiung gerade von der Fruchtbezugsvorschrift ist geprüft" [explicitId, produceId]]

def Facts.sliceScope (f : Facts) : Guard := .all [f.isBoundByRule,
  .check "Teilbetrag und sein Bezug auf die konkret gewertete Entnahme sind bezeichnet"
    (!f.extent.id.isEmpty && 0 < f.extent.value),
  match f.overallValue with
  | some value => .check "Geprüfter Teilbetrag bleibt innerhalb des festgestellten Gesamtwerts" (f.extent.value ≤ value)
  | none => gap "Der Gesamtwert der tatsächlich gezogenen Früchte ist für den ausgewiesenen Ausschnitt geprüft" [benefitsId],
  statement "Geprüfter Wertanteil ist rechtlich und wirtschaftlich aus sämtlichen Früchten dieses Bezugs abgegrenzt"
    f.extent.allocationOfThisFruitValue [benefitsId, restorationId]]

def Facts.affectsUses (f : Facts) : Guard :=
  statement "Gerade in diesem Wertanteil beeinträchtigt die Entnahme die dem Vorerben zustehenden Nutzungen"
    f.extent.reducesBenefitsOwedToHolder [benefitsId, "bgb.100.1.benefits"]

def Facts.restorationReserved (f : Facts) : Guard :=
  statement "Gerade dieser Wertanteil ist nach ordnungsmäßiger Wirtschaft zur Wiederherstellung der Sache zu verwenden"
    f.extent.neededForRestoringUnderOrderlyEconomy [restorationId]

def Facts.retainsValue (f : Facts) : Guard := .all [f.sliceScope, f.affectsUses, .deny f.restorationReserved]

def Facts.retentionExcluded (f : Facts) : Guard := .all [f.sliceScope, .any [.deny f.affectsUses, f.restorationReserved]]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2133-improper-or-necessitated-excess-harvesting-is-qualified" f.harvestId
    "Die nachgewiesene Fruchtentnahme ist ordnungswidrig oder beruht im maßgeblichen Übermaß auf einem besonderen Ereignis."
    [produceId] f.qualifyingHarvest f.pulled.time,
  branch "2133-holder-value-share-for-impairment-excluding-restoration" f.extent.id
    s!"Dem Vorerben gebührt der konkret zugeordnete Wertanteil von {f.extent.value} Einheiten."
    [produceId, benefitsId, restorationId] f.retainsValue f.pulled.time,
  branch "2133-holder-cannot-retain-designated-value-share" f.extent.id
    s!"Der konkret zugeordnete Wertanteil von {f.extent.value} Einheiten gebührt dem Vorerben nach der Nutzungs- und Wiederherstellungsprüfung nicht."
    [produceId, benefitsId, restorationId] f.retentionExcluded f.pulled.time]

end Fruit

namespace OwnUse

structure AssessedValue where
  link : Link
  act : String
  property : String
  amount : Nat
  assessedAt : Tick
  legallyDeterminedForThisReplacement : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  subject : Asset
  act : String
  applied : Observed
  useForOwnBenefit : Evidence := .unknown
  value : Option AssessedValue := none
  release : Option Exemptions.Facts := none
  deriving Repr

def Facts.actualOwnUse (f : Facts) : Guard := .all [f.estate.stage f.applied [ownUseId],
  f.subject.membership f.estate.matter f.applied.time [ownUseId],
  .check "Die Verwendung für eigene Zwecke ist ein konkreter Vorgang" !f.act.isEmpty,
  statement "Der Vorerbe hat den Gegenstand im bezeichneten Umfang nach rechtlicher Prüfung für sich selbst verwendet" f.useForOwnBenefit [ownUseId]]

def Facts.subjectToStatute (f : Facts) : Guard :=
  match f.release, f.applied.time with
  | some r, some t => if r.sameEstate f.estate then .deny (r.applies .value2134 f.act t)
      else gap "Befreiungsakte zum Wertersatz gehört dem konkret beurteilten Nachlass an" [ownUseId, explicitId]
  | _, _ => gap "Mögliche testamentarische Befreiung vom Wertersatz ist konkret geklärt" [ownUseId, explicitId]

def Facts.owesValueReplacement (f : Facts) : Guard := .all [f.actualOwnUse, f.subjectToStatute,
  f.estate.operativeFall [ownUseId],
  ordered f.applied.time f.estate.fall true "Eigenverwendung liegt vor dem Nacherbfall" [ownUseId]]

def Facts.amountScoped (f : Facts) : Guard := .all [f.owesValueReplacement,
  match f.value with
  | some v => .all [
      .check "Bewertung betrifft genau denselben Gegenstand und denselben Eigenverwendungsvorgang"
        (v.link == f.estate.matter.link && v.act == f.act && v.property == f.subject.id && v.assessedAt ≤ f.estate.position.asOf),
      statement "Wert der konkreten Eigenverwendung und maßgeblicher Wertermittlungszeitpunkt sind rechtlich festgestellt"
        v.legallyDeterminedForThisReplacement [ownUseId]]
  | none => gap "Wert des konkret für sich verwendeten Gegenstands ist ermittelt" [ownUseId]]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2134-value-replacement-owed-after-successive-fall" f.subject.id
    "Der Vorerbe schuldet nach Eintritt der Nacherbfolge dem Nacherben Ersatz des Werts des Gegenstands im konkret für sich verwendeten Umfang."
    [ownUseId] f.owesValueReplacement f.estate.fall,
  branch "2134-value-replacement-quantified-within-actually-proven-scope" f.subject.id
    (match f.value with
     | some v => s!"Der im geprüften Umfang ermittelte Wertersatz beträgt {v.amount} Einheiten."
     | none => "Der Umfang des Wertersatzes ist anhand des Gegenstandswerts zu prüfen.")
    [ownUseId] f.amountScoped f.estate.fall,
  branch "2134-additional-fault-based-liability-remains-available" f.subject.id
    "Eine über den Wertersatz hinausgehende Haftung wegen Verschuldens ist in ihren eigenen Voraussetzungen zu prüfen."
    [additionalFaultId] f.actualOwnUse f.applied.time]

end OwnUse

namespace Lease

inductive Kind where
  | tenancy | leasehold | other | unclear | disputed
  deriving Repr, BEq

inductive Reference where
  | substitution | collateral | rentDisposition | rentTransaction | setoff | notification | furtherTransfer
  deriving Repr, BEq

def Reference.label : Reference → String
  | .substitution => "§ 566 · Eintritt und Haftung beim Vermieterwechsel"
  | .collateral => "§ 566a · Mietsicherheit"
  | .rentDisposition => "§ 566b Absatz 1 · Verfügung über die Mietforderung"
  | .rentTransaction => "§ 566c · Rechtsgeschäft über die Mietforderung"
  | .setoff => "§ 566d · Aufrechnung des Mieters"
  | .notification => "§ 566e · Mitteilung und Rücknahme"
  | .furtherTransfer => "§ 567b · Weitere Belastung oder Veräußerung"

def Reference.source : Reference → String
  | .substitution => "bgb.566.1.1.successive-lease-entry-reference"
  | .collateral => "bgb.566a.1.successive-lease-security-reference"
  | .rentDisposition => "bgb.566b.1.1.successive-lease-rent-disposition-reference"
  | .rentTransaction => "bgb.566c.1.successive-lease-rent-transaction-reference"
  | .setoff => "bgb.566d.1.successive-lease-setoff-reference"
  | .notification => "bgb.566e.1.1.successive-lease-notification-reference"
  | .furtherTransfer => "bgb.567b.1.successive-lease-further-transfer-reference"

def referenced : List Reference := [.substitution, .collateral, .rentDisposition, .rentTransaction, .setoff, .notification, .furtherTransfer]

structure AtFall where
  link : Link
  lease : String
  asset : String
  time : Tick
  continuesInDesignatedScope : Evidence := .unknown
  deriving Repr

inductive EntryCause where
  | ordinary (noComparableWaiver : Evidence)
  | comparableWaiver (link : Link) (lease : String) (effective : Observed)
      (legallyAnalogous : Evidence) (wouldEnd : Option Tick) (hypotheticalEndEstablished : Evidence)
  | unclear | disputed
  deriving Repr

structure Demand where
  link : Link
  lease : String
  id : String
  requester : String
  recipient : String
  received : Observed := {}
  validElectionRequest : Evidence := .unknown
  adequatePeriodVerified : Evidence := .unknown
  firstTooLate : Option Tick := none
  deriving Repr

inductive DemandFile where
  | recorded (demand : Demand) (otherwiseCompleteThrough : Tick) (noOtherQualifyingDemand : Evidence)
  | examinedNone (through : Tick) (complete : Evidence)
  | unclear | disputed
  deriving Repr

structure Notice where
  link : Link
  lease : String
  id : String
  sender : String
  recipient : String
  received : Observed := {}
  otherwiseValidAndLeaseStillInForce : Evidence := .unknown
  statutoryNoticePeriodMet : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  property : Asset
  id : String
  lessor : String
  tenant : String
  kind : Kind := .unclear
  established : Observed := {}
  effectiveContractAndLessorCapacity : Evidence := .unknown
  snapshotAtFall : Option AtFall := none
  entitledSuccessorInCorrespondingScope : Evidence := .unknown
  stillInForceAtAssessment : Evidence := .unknown
  cause : EntryCause := .unclear
  demands : DemandFile := .unclear
  notice : Option Notice := none
  deriving Repr

def Facts.contractAtFall (f : Facts) : Guard :=
  let refs := [leaseId]
  .all [f.estate.stage f.established refs, f.estate.operativeFall refs,
    f.property.membership f.estate.matter f.established.time refs,
    ordered f.established.time f.estate.fall true "Das Miet- oder Pachtverhältnis entstand als Geschäft des Vorerben vor dem Nacherbfall" refs,
    .check "Ausgangsvermieter ist dieser Vorerbe. Vertrag und Gegenpartei sind konkret bezeichnet."
      (f.lessor == f.estate.holder && !f.id.isEmpty && !f.tenant.isEmpty && f.tenant != f.lessor),
    statement "Der Vertrag betrifft ein Nachlassgrundstück oder ein eingetragenes Nachlassschiff"
      (match f.property.kind with
       | .parcel n | .registeredShip n => if n.isEmpty then .unknown else .yes
       | .unclear => .unknown | .disputed => .disputed | _ => .no) refs,
    statement "Das festgestellte Geschäft ist rechtlich Miete oder Pacht"
      (match f.kind with | .tenancy | .leasehold => .yes | .other => .no | .unclear => .unknown | .disputed => .disputed) refs,
    statement "Der Vorerbe hat gerade in dieser Stellung den bezeichneten Vertrag im geprüften Umfang wirksam geschlossen"
      f.effectiveContractAndLessorCapacity refs,
    match f.snapshotAtFall, f.estate.fall with
    | some s, some t => if s.link == f.estate.matter.link && s.lease == f.id && s.asset == f.property.id && s.time == t then
        statement "Genau dieses Vertragsverhältnis bestand im ausgewiesenen Ausschnitt bei Eintritt der Nacherbfolge fort"
          s.continuesInDesignatedScope refs
      else gap "Fortbestandsermittlung betrifft denselben Vertrag, das Objekt und den Zeitpunkt des Nacherbfalls" refs
    | _, _ => gap "Der Fortbestand des konkreten Vertrags bei Eintritt der Nacherbfolge ist festgestellt" refs]

def Facts.successorRole (f : Facts) : Guard := statement
  "Der bezeichnete Nacherbe ist für den konkreten Miet- oder Pachtvertrag in die entsprechende Eigentümerstellung einbezogen"
  f.entitledSuccessorInCorrespondingScope [leaseId, noticeRightRef, tenantRequestRef]

def Facts.afterWaitingPeriod (f : Facts) (atTime : Tick) : Guard :=
  let refs := [leaseId, noticeRightRef, renunciationRef]
  match f.cause with
  | .ordinary checked => .all [statement "Im konkreten Übergang liegt kein dem Verzicht entsprechender Sonderfall vor" checked refs,
      ordered f.estate.fall (some atTime) false "Kündigungsbefugnis entsteht frühestens mit Wirksamwerden der Nacherbenstellung" refs]
  | .comparableWaiver link agreement relinquished analogous wouldEnd legal =>
    if link == f.estate.matter.link && agreement == f.id then
      .all [relinquished.byTime "Für den Übergang kausaler Verzichtsvorgang ist festgestellt" f.estate.position.asOf refs,
        statement "Der Verzicht ist im konkreten Nacherbfall rechtlich dem in § 1056 Absatz 2 Satz 2 geregelten Fall zuzuordnen" analogous refs,
        ordered relinquished.time f.estate.fall false "Der Verzicht liegt spätestens im tatsächlich bewirkten Übergang" refs,
        statement "Im Vergleichsverlauf ist der rechtlich maßgebliche Übergang ohne diesen Verzicht zeitlich festgestellt" legal refs,
        ordered f.estate.fall wouldEnd false "Vergleichszeitpunkt liegt beim tatsächlichen oder nach dem tatsächlichen Übergang" refs,
        ordered wouldEnd (some atTime) false "Kündigung erfolgt frühestens beim rechtlich bestimmten Übergang ohne den Verzicht" refs]
    else gap "Der vergleichbare Verzicht ist genau diesem Vertrag und Übergang zugeordnet" refs
  | .unclear => gap "Der normale oder verzichtsbedingte Übergang und ein möglicher Wartezeitraum sind geprüft" refs
  | .disputed => statement "Die für den Beginn der Kündigungsmöglichkeit relevante Übergangsart ist streitig" .disputed refs

def Facts.demandBound (f : Facts) (d : Demand) : Bool :=
  d.link == f.estate.matter.link && d.lease == f.id && !d.id.isEmpty && d.requester == f.tenant && d.recipient == f.estate.position.nominee

def Facts.demandBy (f : Facts) (d : Demand) (atTime : Tick) (separateAct : Bool := false) : Guard :=
  let refs := [leaseId, tenantRequestRef, responsePeriodRef]
  if !f.demandBound d then gap "Aufforderung richtet sich auf dasselbe Vertragsverhältnis und an die entsprechende Eigentümerperson" refs
  else if separateAct && d.received.time == some atTime && d.received.occurred == .yes then
    gap "Aufforderung und Kündigung sind zeitgleich markiert. Ihre Reihenfolge ist offen." refs
  else .all [f.successorRole, d.received.byTime "Aufforderung des richtigen Mieters oder Pächters ist tatsächlich zugegangen" atTime refs,
    ordered f.estate.fall d.received.time false "Aufforderung ist frühestens ab dem Nacherbfall zugegangen" refs,
    statement "Die Aufforderung verlangt eine Erklärung über die Ausübung genau dieses besonderen Kündigungsrechts" d.validElectionRequest refs,
    statement "Angemessenheit und erster ausgeschlossener Zeitpunkt der gerade mit dieser Aufforderung bestimmten Frist sind rechtlich geprüft"
      d.adequatePeriodVerified refs,
    ordered d.received.time d.firstTooLate true "Erster ausgeschlossener Zeitpunkt liegt nach dem Aufforderungszugang" refs]

def Facts.responseWindow (f : Facts) (atTime : Tick) (separateAct : Bool := false) : Guard :=
  let refs := [leaseId, responsePeriodRef]
  let complete := fun through (value : Evidence) => .all [
    .check "Vollständige Aufforderungsakte erfasst genau den geprüften Zeithorizont" (atTime ≤ through && through ≤ f.estate.position.asOf),
    statement "Keine weitere einschlägige Aufforderung ist für diesen Zeithorizont erfolgt" value refs]
  match f.demands with
  | .examinedNone through value => if (complete through value).established then complete through value
      else gap "Akte zu einer möglichen kürzeren Erklärungsfrist ist bis zur geprüften Kündigung vollständig" refs value
  | .recorded d through value => .any [
      .all [.deny (f.demandBy d atTime separateAct), if (complete through value).established then complete through value
        else gap "Ob eine andere bis zur Kündigung wirksame Aufforderung zugegangen ist, ist geprüft" refs value],
      .all [f.demandBy d atTime separateAct,
        match d.firstTooLate with
        | some endMark => .check "Die Kündigung liegt vor dem ersten rechtlich ausgeschlossenen Zeitpunkt" (atTime < endMark)
        | none => gap "Der letzte zulässige Erklärungszeitraum ist rechtlich bestimmt" refs,
        if (complete through value).established then complete through value
          else gap "Weitere Aufforderungen und eine mögliche frühere Ausschlussgrenze sind geprüft" refs value]]
  | .unclear => gap "Ob und mit welcher Frist der Mieter oder Pächter die Erklärung wirksam verlangt hat, ist geprüft" refs
  | .disputed => statement "Die Vollständigkeit des Aufforderungs- und Fristenbefunds ist streitig" .disputed refs

def Facts.hasSpecialNoticeRightAt (f : Facts) (t : Tick) (separateAct : Bool := false) : Guard := .all [f.contractAtFall, f.successorRole,
  .check "Die Befugnis wird bis zum bezeichneten Bewertungszeitpunkt geprüft" (t ≤ f.estate.position.asOf),
  f.afterWaitingPeriod t, f.responseWindow t separateAct]

def Facts.validNotice (f : Facts) : Guard :=
  let refs := [leaseId, noticeRightRef, renunciationRef, responsePeriodRef]
  match f.notice with
  | some n => .all [
      .check "Kündigung und Beteiligte gehören zu genau diesem Vertrag"
        (n.link == f.estate.matter.link && n.lease == f.id && !n.id.isEmpty && n.sender == f.estate.position.nominee && n.recipient == f.tenant),
      n.received.byTime "Kündigung ist dem richtigen Mieter oder Pächter tatsächlich zugegangen" f.estate.position.asOf refs,
      match n.received.time with
      | some t => f.hasSpecialNoticeRightAt t true
      | none => gap "Kündigung und rechtlich einschlägige Zeitfenster sind zeitlich zugeordnet" refs,
      statement "Vertrag besteht bei Zugang fort und die Kündigung ist im Übrigen wirksam" n.otherwiseValidAndLeaseStillInForce refs,
      statement "Die gesetzliche Kündigungsfrist für den konkreten Vertrag und Erklärungstermin ist eingehalten" n.statutoryNoticePeriodMet refs]
  | none => gap "Eine wirksame und fristgerechte Kündigung ist in der konkreten Vertragsakte geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let base := f.contractAtFall
  let now := f.estate.position.asOf
  let demand := match f.demands with
    | .recorded d _ _ => f.demandBy d now
    | .examinedNone through .yes => if through == now then .bottom else gap "Aufforderung ist bis zur Bewertung erfasst" [tenantRequestRef]
    | .disputed => statement "Eine rechtlich qualifizierte Aufforderung ist streitig" .disputed [tenantRequestRef]
    | _ => gap "Eine tatsächlich qualifizierte Aufforderung ist festgestellt" [tenantRequestRef]
  [branch "2135-contract-at-fall-in-scope-of-corresponding-lease-rules" f.id
    "Auf den beim Nacherbfall fortbestehenden konkreten Vertrag ist § 1056 entsprechend anzuwenden."
    [leaseId] base f.estate.fall] ++
  referenced.map (fun r => branch ("2135-1056-referred-" ++ toString (repr r)) f.id
    ("Zur entsprechenden Anwendung auf dieses Vertragsverhältnis gehört " ++ r.label ++ ". Die Einzelwirkung hat eigene Voraussetzungen.")
    [leaseId, ordinaryLeaseRef, r.source] base f.estate.fall) ++
  [branch "2135-1056-successor-may-use-special-notice-at-assessment" f.id
    "Der Nacherbe darf im geprüften Ausschnitt derzeit mit der einschlägigen gesetzlichen Kündigungsfrist kündigen."
    [leaseId, noticeRightRef, renunciationRef, responsePeriodRef] (.all [f.hasSpecialNoticeRightAt now,
      statement "Das Vertragsverhältnis besteht am geprüften Bewertungsstichtag fort" f.stillInForceAtAssessment [leaseId]]) (some now),
   branch "2135-1056-tenant-may-require-successor-position-on-termination" f.id
    "Der Mieter oder Pächter kann unter Bestimmung einer angemessenen Frist eine Erklärung zur Ausübung des Kündigungsrechts verlangen."
    [leaseId, tenantRequestRef] (.all [base, f.successorRole]) f.estate.fall,
   branch "2135-1056-deadline-binds-for-qualified-demand" f.id
    "Die wirksame Aufforderung begrenzt die Ausübung der Kündigung bis zum Ablauf der rechtlich bestimmten Erklärungsfrist."
    [leaseId, tenantRequestRef, responsePeriodRef] (.all [base, demand])
    (match f.demands with | .recorded d _ _ => d.received.time | _ => none),
   branch "2135-1056-special-termination-received-in-required-period" f.id
    "Die Kündigung erfüllt die geprüften besonderen Zeit- und Zuordnungsvoraussetzungen."
    [leaseId, noticeRightRef, renunciationRef, responsePeriodRef] f.validNotice (f.notice.bind (·.received.time))]

end Lease

namespace LimitedReturn

open SuccessiveInheritanceAdministration.Expenditure (Item SurrenderEvidence)

structure Remaining where
  link : Link
  asset : String
  extent : String
  holder : String
  atFall : Tick
  stillWithInitialHeir : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  property : Asset
  release : Exemptions.Facts
  remaining : Option Remaining := none
  deriving Repr

def Facts.sameEstate (f : Facts) (e : Estate) : Bool :=
  sameEstateScope f.estate e

def Facts.sameAsset (f : Facts) (a : Asset) : Bool :=
  f.property.link == a.link && f.property.id == a.id && f.property.extent == a.extent && f.property.kind == a.kind

def Facts.limited (f : Facts) : Guard :=
  let refs := [remainReturnId, remainId, freeId]
  .all [f.estate.operativeFall refs,
    f.property.membership f.estate.matter f.property.fromEstateAt refs,
    ordered f.property.fromEstateAt f.estate.fall false "Bezeichnung eines Nachlassgegenstands beruht auf einer Feststellung spätestens beim Nacherbfall" refs,
    if f.release.sameEstate f.estate then f.release.implied
    else gap "Die gesetzliche Befreiung nach § 2137 betrifft genau den geprüften Nachlass" refs]

def Facts.present (f : Facts) : Guard :=
  let refs := [remainReturnId]
  match f.remaining, f.estate.fall with
  | some r, some t => if r.link == f.estate.matter.link && r.asset == f.property.id && r.extent == f.property.extent &&
      r.holder == f.estate.holder && r.atFall == t then
    statement "Der erfasste Nachlassgegenstand war bei Eintritt der Nacherbfolge im geprüften Umfang noch beim Vorerben vorhanden"
      r.stillWithInitialHeir refs
    else gap "Verbleib betrifft denselben Gegenstand und Umfang beim konkret bestimmten Vorerben zum Zeitpunkt des Nacherbfalls" refs
  | _, _ => gap "Der Verbleib dieses Gegenstands beim Vorerben zum Zeitpunkt des Nacherbfalls ist festgestellt" refs

def Facts.returnOwed (f : Facts) : Guard := .all [f.limited, f.present]

def Facts.noReturnUnderLimit (f : Facts) : Guard := .all [f.limited, .deny f.present]

structure Expense where
  purpose : Item
  noReturnBecauseOfStatutoryLimitation : Evidence := .unknown
  deriving Repr

def Facts.expenseBound (f : Facts) (x : Expense) : Guard :=
  let i := x.purpose
  let refs := [reimburseBarId]
  .all [.check "Aufwendung ist genau diesem Nachlassgegenstand und der geprüften Vorerbenstellung zugeordnet"
      (f.sameEstate i.estate && f.sameAsset i.property),
    i.scope refs, i.payment false refs,
    ordered i.spent.time f.estate.fall true "Die bezeichnete Verwendung wurde vor dem Nacherbfall tatsächlich erbracht" refs]

def Facts.reimbursementBarred (f : Facts) (x : Expense) : Guard := .all [f.noReturnUnderLimit, f.expenseBound x,
  statement "Gerade aufgrund dieser gesetzlichen Herausgabebeschränkung fehlt für die bezeichnete Sache die Herausgabepflicht"
    x.noReturnBecauseOfStatutoryLimitation [reimburseBarId]]

def Facts.expenseEvidence (f : Facts) (x : Expense) : Option SurrenderEvidence :=
  let i := x.purpose
  if !f.sameEstate i.estate || !f.sameAsset i.property || !(f.expenseBound x).established then none
  else if (f.reimbursementBarred x).established then
    some ⟨f.estate.matter.link, i.id, i.property.id, f.estate.position.asOf, f.estate.fall, .noSurrenderBecauseOf2137 .yes⟩
  else if f.returnOwed.established then
    some ⟨f.estate.matter.link, i.id, i.property.id, f.estate.position.asOf, f.estate.fall, .remainsAndMustBeSurrendered .yes⟩
  else none

def Facts.withEarlierReimbursement (f : Facts) (x : Expense) (prior : Option SurrenderEvidence) : Option SurrenderEvidence :=
  match f.expenseEvidence x with
  | none => prior
  | some derived =>
    let p := prior.filter (fun r => r.link == derived.link && r.expense == derived.expense && r.thing == derived.thing &&
      r.atAssessment == derived.atAssessment && r.atSuccessiveFall == derived.atSuccessiveFall)
    let old := factValue (SurrenderEvidence.permits p x.purpose)
    let next := factValue (SurrenderEvidence.permits (some derived) x.purpose)
    if reconcile old next == .disputed then some { derived with effect := .disputed } else some derived

def Facts.withEarlierReturn (f : Facts) (d : SuccessiveInheritanceProtection.Surrender.Facts) :
    SuccessiveInheritanceProtection.Surrender.Facts :=
  if !f.sameEstate d.estate || !f.sameAsset d.property then d
  else match f.estate.fall with
  | none => d
  | some t =>
    if f.limited.established then
      let present := factValue f.present
      let r : SuccessiveInheritanceProtection.Surrender.Remaining := ⟨f.estate.matter.link, f.property.id, t, .yes, present⟩
      let treatment : SuccessiveInheritanceProtection.Surrender.Treatment := match d.treatment with
        | .ordinary .yes | .disputed => .disputed
        | .separatelyExcluded .yes => if present == .yes || present == .disputed then .disputed else .separatelyExcluded .yes
        | .limitedToRemaining p =>
          if p.link != r.link || p.asset != r.asset || p.atFall != r.atFall then .limitedToRemaining r
          else if reconcile p.testamentaryLimitationAppliesToThisAsset .yes == .disputed then .disputed
          else .limitedToRemaining { r with stillPresentWithInitialHeir := reconcile p.stillPresentWithInitialHeir present }
        | _ => .limitedToRemaining r
      { d with treatment := treatment }
    else if f.release.sameEstate f.estate && f.release.implied.established false &&
        (f.release.applies .surrender2130 d.property.id t).established then
      let treatment : SuccessiveInheritanceProtection.Surrender.Treatment := match d.treatment with
        | .ordinary .yes | .disputed => .disputed
        | .limitedToRemaining p =>
          if p.link == f.estate.matter.link && p.asset == f.property.id && p.atFall == t &&
              (p.testamentaryLimitationAppliesToThisAsset == .yes || p.testamentaryLimitationAppliesToThisAsset == .disputed) then .disputed
          else .separatelyExcluded .yes
        | _ => .separatelyExcluded .yes
      { d with treatment := treatment }
    else d

def Facts.findings (f : Facts) (x : Option Expense := none) : List (Branch String) := [
  branch "2138-only-estate-items-remaining-at-fall-are-owed-in-remainder-regime" f.property.id
    "Der beim Vorerben in diesem Umfang beim Nacherbfall verbliebene Erbschaftsgegenstand ist herauszugeben."
    [remainReturnId, remainId, freeId] f.returnOwed f.estate.fall,
  branch "2138-absent-item-excluded-from-return-under-remainder-regime" f.property.id
    "Für diesen beim Vorerben beim Nacherbfall fehlenden Gegenstand entfällt die Herausgabepflicht in diesem gesetzlichen Ausschnitt."
    [remainReturnId, remainId, freeId] f.noReturnUnderLimit f.estate.fall] ++
  x.elim [] (fun expense => [branch "2138-expense-reimbursement-barred-only-due-to-limited-surrender" expense.purpose.id
    "Der Vorerbe erhält für die konkret zugeordnete Verwendung keinen Ersatz, wenn gerade diese Herausgabebeschränkung den Gegenstand ausnimmt."
    [remainReturnId, reimburseBarId] (f.reimbursementBarred expense) f.estate.fall])

end LimitedReturn

namespace Damages

inductive Reach where
  | under2137 (release : Exemptions.Facts)
  | independentlyExamined (link : Link) (claim : String) (legallyApplies : Evidence)
  | unclear | disputed
  deriving Repr

inductive Subject where
  | asset (property : Asset)
  | estatePortion (link : Link) (portion extent : String) (legallyDefined : Evidence)
  deriving Repr

def Subject.id : Subject → String
  | .asset a => a.id
  | .estatePortion _ portion _ _ => portion

def Subject.extent : Subject → String
  | .asset a => a.extent
  | .estatePortion _ _ extent _ => extent

def Subject.identified (s : Subject) (e : Estate) (refs : List String) : Guard := match s with
  | .asset a => a.identified e.matter
  | .estatePortion link portion extent checked => .all [
      .check "Die Verminderung betrifft einen konkret bezeichneten Gesamtnachlass oder restlichen Teilumfang"
        (link == e.matter.link && !portion.isEmpty && !extent.isEmpty),
      statement "Dieser Ausschnitt der Erbschaft ist im rechtlich ausgewiesenen Umfang zugeordnet" checked refs]

def Subject.atAct (s : Subject) (e : Estate) (t : Option Tick) (refs : List String) : Guard := match s with
  | .asset a => a.membership e.matter t refs
  | .estatePortion .. => s.identified e refs

def Subject.sameScope (a b : Subject) : Bool := match a, b with
  | .asset a, .asset b => a.link == b.link && a.id == b.id && a.extent == b.extent && a.kind == b.kind
  | .estatePortion link id extent _, .estatePortion link' id' extent' _ => link == link' && id == id' && extent == extent'
  | _, _ => false

structure Reduction where
  link : Link
  act : String
  affected : Subject
  holder : String
  affectedHeir : String
  carriedOut : Observed := {}
  actuallyReducedEstateInExtent : Evidence := .unknown
  specificallyIntendedToHarmSuccessor : Evidence := .unknown
  deriving Repr

structure Loss where
  link : Link
  claim : String
  act : String
  subject : String
  extent : String
  sustainedBy : String
  injury : Observed := {}
  actualLossExactlyCausedByThisAct : Evidence := .unknown
  amount : Option Nat := none
  amountLegallyDetermined : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  id : String
  subject : Subject
  action : String
  liableHolder : String
  claimant : String
  reach : Reach := .unclear
  gift : Option SuccessiveInheritanceAssets.Disposition.Facts := none
  reduction : Option Reduction := none
  loss : Option Loss := none
  deriving Repr

def Facts.common (f : Facts) : Guard :=
  let refs := [giftLiabilityId, deliberateLiabilityId]
  .all [f.estate.operativeFall refs, f.estate.position.firstIs f.liableHolder refs, f.subject.identified f.estate refs,
    .check "Anspruch bezeichnet genau den Nacherben, Vorerben, betroffenen Ausschnitt und den verletzenden Vorgang"
      (!f.id.isEmpty && !f.action.isEmpty && f.liableHolder == f.estate.holder && f.claimant == f.estate.position.nominee),
    match f.reach with
    | .under2137 a => if a.sameEstate f.estate then a.implied
        else gap "Restnachlassklausel und Schadensersatzanspruch betreffen dieselbe Nachlassstellung" refs
    | .independentlyExamined link id checked => if link == f.estate.matter.link && id == f.id then
        statement "Persönlicher Schadensersatz aus § 2138 Absatz 2 ist in dieser konkreten Stellung außerhalb der geprüften § 2137-Fälle rechtlich einschlägig"
          checked refs
      else gap "Die gesonderte rechtliche Prüfung der Reichweite erfasst genau den bezeichneten Anspruch" refs
    | .unclear => gap "Anwendungsbereich von § 2138 Absatz 2 in der konkreten Nacherbenstellung ist geklärt" refs
    | .disputed => statement "Anwendbarkeit von § 2138 Absatz 2 in der geprüften Rechtsstellung ist streitig" .disputed refs]

def Facts.lossFrom (f : Facts) (actAt : Option Tick) : Guard :=
  let refs := [giftLiabilityId, deliberateLiabilityId]
  match f.loss with
  | some d => if d.link == f.estate.matter.link && d.claim == f.id && d.act == f.action && d.subject == f.subject.id &&
      d.extent == f.subject.extent && d.sustainedBy == f.claimant then
    .all [d.injury.byTime "Schaden des Nacherben in diesem Umfang ist tatsächlich eingetreten" f.estate.position.asOf refs,
      ordered actAt d.injury.time false "Der kausale Vorgang liegt spätestens beim zugeordneten Schadenseintritt" refs,
      statement "Genau der bezeichnete Vorgang hat den rechtlich ersatzfähigen Schaden dieser Person verursacht"
        d.actualLossExactlyCausedByThisAct refs]
    else gap "Schaden und Prüfung der Kausalität betreffen denselben Anspruch, Vorgang, Gegenstand, Umfang und Nacherben" refs
  | none => gap "Tatsächlicher ersatzfähiger Schaden und Kausalität sind für den bezeichneten Umfang festgestellt" refs

def Facts.giftDamages (f : Facts) : Guard :=
  let refs := [giftLiabilityId, "bgb.2113.2.1.gratuitous-disposition-or-gift-promise"]
  .all [f.common, match f.gift, f.subject with
    | some g, .asset a =>
      let s := g.scope
      if sameEstateScope s.estate f.estate && s.estate.holder == f.liableHolder &&
          s.action == f.action && (Subject.asset s.asset).sameScope (.asset a) then
        .all [g.giftAtFall, .deny (g.approval.override s), f.lossFrom s.performed.time]
      else gap "Schenkungsakte ist genau dem schädigenden Verfügungsvorgang über diesen Erbschaftsgegenstand zugeordnet" refs
    | _, .estatePortion .. => gap "Für den Schenkungstatbestand sind Verfügung, Erbschaftsgegenstand und dessen Wirkung einzeln zuzuordnen" refs
    | none, _ => gap "Konkrete Zuwiderhandlung gegen § 2113 Absatz 2 ist geprüft" refs]

def Facts.intentionalDamages (f : Facts) : Guard :=
  let refs := [deliberateLiabilityId]
  .all [f.common, match f.reduction with
    | some r =>
      if r.link == f.estate.matter.link && r.act == f.action && r.affected.sameScope f.subject &&
          r.holder == f.liableHolder && r.affectedHeir == f.claimant then .all [
        f.estate.stage r.carriedOut refs, r.affected.atAct f.estate r.carriedOut.time refs,
        ordered r.carriedOut.time f.estate.fall true "Die bezeichnete Verminderung liegt vor dem Nacherbfall" refs,
        statement "Dieser Vorgang hat die Erbschaft im geprüften Umfang tatsächlich vermindert" r.actuallyReducedEstateInExtent refs,
        statement "Der Vorerbe hat gerade in der Absicht gehandelt, diesen Nacherben zu benachteiligen" r.specificallyIntendedToHarmSuccessor refs,
        f.lossFrom r.carriedOut.time]
      else gap "Die Verminderungsakte gehört zu demselben Vorgang und der geprüften Benachteiligung des konkret Berechtigten" refs
    | none => gap "Ob eine absichtliche Verminderung der Erbschaft zum Nachteil des Nacherben festgestellt ist, ist geprüft" refs]

def Facts.amountScoped (f : Facts) : Guard := .all [.any [f.giftDamages, f.intentionalDamages],
  let refs := [giftLiabilityId, deliberateLiabilityId]
  match f.loss with
  | some d => match d.amount with
    | none => gap "Die Höhe des kausal zugeordneten Schadens ist ermittelt" refs d.amountLegallyDetermined
    | some 0 =>
      if d.amountLegallyDetermined == .yes && d.actualLossExactlyCausedByThisAct == .yes then
        statement "Bezifferung mit null widerspricht dem rechtlich festgestellten ersatzfähigen Schaden" .disputed refs
      else gap "Rechtlich erheblicher Schaden ist mit einem tragfähigen Betrag zugeordnet" refs d.amountLegallyDetermined
    | some _ => statement "Der bezifferte Umfang dieses Schadens ist rechtlich ermittelt" d.amountLegallyDetermined refs
  | none => gap "Die Höhe des kausal zugeordneten Schadens ist ermittelt" refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let start := do
    let fall ← f.estate.fall
    let injury ← f.loss.bind (·.injury.time)
    return max fall injury
  [branch "2138-personal-damages-for-disposition-against-gift-restriction" f.id
    "Der Vorerbe schuldet wegen der Verfügung entgegen § 2113 Absatz 2 im kausal belegten Umfang Schadensersatz."
    [giftLiabilityId] f.giftDamages start,
  branch "2138-personal-damages-for-intentionally-disadvantaging-reduction" f.id
    "Die absichtliche und schadensursächliche Nachlassverminderung verpflichtet den Vorerben gegenüber diesem Nacherben zum Schadensersatz."
    [deliberateLiabilityId] f.intentionalDamages start,
  branch "2138-personal-replacement-quantified-within-proven-scope" f.id
    (match f.loss.bind (·.amount) with
    | some value => s!"Der im geprüften Umfang ermittelte Schadensersatz beträgt {value} Einheiten."
    | none => "Die Höhe des kausal zugeordneten Schadens ist zu ermitteln.")
    [giftLiabilityId, deliberateLiabilityId] f.amountScoped start]

end Damages

namespace Examples

open SuccessiveInheritanceProtection (ProcessKey)
open SuccessiveInheritanceAdministration.Expenditure (SurrenderEvidence)

private def fixture (id description : String) (fallAt : Option Tick := some 90) : Estate :=
  let m : Matter := ⟨⟨⟨⟨id, description, 170, .yes⟩, "Testament K", "Gero", .at 4⟩,
    "Nacherbenanordnung S", "Nachlass Gero", 25, .yes, .yes, .unknown, .yes⟩, "Hofteil", .yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link, "Berta", some 25, .natural .yes, .yes, none, .unclear⟩
  let a : SuccessiveInheritance.Arrangement := ⟨m, .named "Alin" m.position .yes, .named successor,
    .leftUnspecified .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
  let time : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := a }
    initial := some ⟨m.link, "Alin", .at 25, .yes⟩
    deathOfInitial := fallAt.map fun t => ⟨m.link, "Tod des Vorerben", "Alin", .at t, .yes⟩ }
  let p : SuccessiveInheritanceContinuation.Position := ⟨time, .deathOfInitial, "Berta"⟩
  let fall : SuccessiveInheritanceContinuation.FallRecord := ⟨p,
    if fallAt.isNone then some ⟨m.link, "Berta", 170, true, .yes⟩ else none⟩
  ⟨⟨fall, ⟨m.link, 25, some 250, .yes⟩, .openRecord, .ruledOut .yes⟩, "Alin", if fallAt.isSome then .yes else .no⟩

private def asset (e : Estate) (id : String) (kind : AssetKind) (first : Tick) : Asset :=
  ⟨e.matter.link, id, "genau erfasster Teilumfang", kind, some first, .yes⟩

private def noRelease (e : Estate) : Exemptions.Facts := ⟨e, {
  link := e.matter.link
  id := "Verfügung S des Testaments K"
  testator := e.matter.gift.will.testator
  initial := e.holder
  successor := e.position.nominee
  issued := .at 4
  validAndLegallyAppliesToThisInheritance := .yes
  explicitDossierComplete := .yes
  remainderAppointment := .no
  freeDispositionClause := .no
  interpretiveDoubt := .no }⟩

private def remains (e : Estate) : Exemptions.Facts :=
  let r := noRelease e
  { r with instruction := { r.instruction with remainderAppointment := .yes } }

private def grant (e : Estate) (p : Provision) (extent : Exemptions.Extent) : Exemptions.Facts :=
  let r := noRelease e
  { r with instruction := { r.instruction with explicit := [⟨p, extent, .yes⟩] } }

private def output (e : Estate) (findings : List (Branch String)) (notes : List String) : PackageCase :=
  e.matter.gift.will.review.toCase findings (notes ++ [
    "Der ursprüngliche Erbfall und die Nacherbenstellung, der tatsächliche Nacherbfall sowie die geprüfte frühere Handlung sind getrennt datiert.",
    "Rechtlich vorgeprüfte Tatsachen und Wertungen betreffen den jeweils individuell bestimmten Nachlass, Gegenstand und Umfang."])

private def status (g : Guard) : Evidence := factValue g

private def crop (id description : String) (use restoration : Evidence) : Fruit.Facts :=
  let e := fixture id description
  ⟨e, asset e "Obstwiese P" (.parcel "Flur P") 43, "Fruchtbezug F", .at 43, .yes, .fruitOfThing .yes,
    .contraryToOrderlyEconomy .yes, some 500, ⟨"geprüfter Anteil F1", 140, .yes, use, restoration⟩, some (noRelease e)⟩
private def fruitShare := crop "T2133-irregular-harvest-affects-benefits-and-preserves-positive-share"
  "Alin zieht wider ordnungsmäßige Wirtschaft Früchte im Wert von 500 Einheiten. Ein gesondert abgegrenzter Teilbetrag von 140 beeinträchtigt ihre gebührenden Nutzungen. Er ist zur Wiederherstellung nicht erforderlich." .yes .no
private def fruitRestoration := crop "T2133-restoration-consumes-the-same-value-share-despite-use-impairment"
  "Der abgegrenzte Wertanteil beeinträchtigt gebührende Nutzungen und ist nach rechtlicher Prüfung zur Wiederherstellung der Sache zu verwenden." .yes .yes
private def fruitNoLoss := crop "T2133-failure-to-show-any-loss-of-benefits-in-value-share"
  "Der bezeichnete Wertanteil betrifft ausdrücklich keine dem Vorerben gebührenden Nutzungen." .no .no
private def fruitRestorationUnknown := crop "T2133-restoration-scope-left-open"
  "Die Beeinträchtigung der gebührenden Nutzungen ist bis zur Höhe des bezeichneten Wertanteils festgestellt. Seine notwendige Verwendung zur Wiederherstellung ist offen." .yes .unknown
private def fruitEmergency (verified : Evidence) : Fruit.Facts :=
  let f := crop (if verified == .yes then "T2133-necessary-excess-harvest-after-external-event" else "T2133-special-event-causal-scope-open")
    (if verified == .yes then "Eine nachweislich vor der Entnahme liegende besondere Lage machte den Mehrbezug im bezeichneten Umfang nötig."
      else "Das besondere Vorereignis ist festgestellt. Ob es den Mehrbezug in genau diesem Umfang notwendig machte, ist offen.") .yes .no
  { f with classification := .excessNecessitatedByEvent ⟨f.estate.matter.link, "Sonderlage E", f.estate.holder, .at 33, .yes⟩ .yes verified }
private def fruitEmergencyAfter : Fruit.Facts :=
  let f := crop "T2133-special-event-after-harvest-does-not-cause-it"
    "Das als Grund benannte Sonderereignis tritt erst nach dem vorangegangenen Übermaßbezug ein." .yes .no
  { f with classification := .excessNecessitatedByEvent ⟨f.estate.matter.link, "Sonderlage E", f.estate.holder, .at 53, .yes⟩ .yes .yes }
private def fruitExempt : Fruit.Facts :=
  let f := crop "T2133-exact-testamentary-release-exempts-harvest-rule"
    "Das ausgewertete Testament befreit von § 2133 gerade hinsichtlich dieses Fruchtbezugs." .yes .yes
  { f with release := some (grant f.estate .fruits2133 (.exactSubject f.harvestId)) }

private def usingPersonally (id description : String) (uses : Evidence) (fallAt : Option Tick := some 90) : OwnUse.Facts :=
  let e := fixture id description fallAt
  let a := asset e "Maschine M" .movable 55
  ⟨e, a, "Eigenverwendung V", .at 55, uses,
    some ⟨e.matter.link, "Eigenverwendung V", a.id, 600, 55, .yes⟩, some (noRelease e)⟩
private def useValue := usingPersonally "T2134-proven-personal-use-value-replacement-on-fall"
  "Alin verwendet die Nachlassmaschine bei t55 tatsächlich für sich. Der rechtlich ermittelte Wertersatz von 600 Einheiten ist beim Nacherbfall t90 zu beurteilen." .yes
private def useBeforeFall := usingPersonally "T2134-personal-use-before-proven-successive-fall"
  "Die Verwendung für eigene Zwecke ist festgestellt. Der Nacherbfall ist am Bewertungszeitpunkt noch nicht eingetreten." .yes none
private def useNeedsValue : OwnUse.Facts :=
  let f := usingPersonally "T2134-replacement-ground-established-with-value-open"
    "Eigenverwendung und Nacherbfall sind festgestellt. Die Bewertung des verwendeten Gegenstands ist ungeklärt." .yes
  { f with value := none }
private def useNotPersonal := usingPersonally "T2134-no-private-use-for-estate-related-use"
  "Die tatsächliche Verwendung diente nach ausdrücklicher Feststellung im bezeichneten Umfang ausschließlich dem Nachlass." .no
private def useExempt : OwnUse.Facts :=
  let f := usingPersonally "T2134-express-release-removes-value-replacement-with-fault-assessment-separate"
    "Die geprüfte Befreiung umfasst den Wertersatz für diese Eigenverwendung. Eine Haftung wegen Verschuldens wird gesondert geprüft." .yes
  { f with release := some (grant f.estate .value2134 .entireProvision) }

private def lease (id description : String) (kind : AssetKind := .parcel "Flur P") (continuity : Evidence := .yes) : Lease.Facts :=
  let e := fixture id description
  {
    estate := e
    property := asset e "Pachtgegenstand P" kind 40
    id := "Pachtvertrag P"
    lessor := e.holder
    tenant := "Cem"
    kind := .leasehold
    established := .at 40
    effectiveContractAndLessorCapacity := .yes
    snapshotAtFall := some ⟨e.matter.link, "Pachtvertrag P", "Pachtgegenstand P", 90, continuity⟩
    entitledSuccessorInCorrespondingScope := .yes
    stillInForceAtAssessment := .yes
    cause := .ordinary .yes
    demands := .examinedNone 170 .yes
    notice := some ⟨e.matter.link, "Pachtvertrag P", "Kündigung N", "Berta", "Cem", .at 125, .yes, .yes⟩ }
private def landLease := lease "T2135-continuing-land-lease-and-successor-special-notice"
  "Die vom Vorerben wirksam eingegangene Grundstückspacht dauert über den Nacherbfall fort. Bertas Kündigung geht Cem unter Einhaltung der gesetzlich beurteilten Kündigungsfrist zu."
private def shipLease := lease "T2135-registered-ship-has-corresponding-lease-effects"
  "Der Vorerbe hat ein im Schiffsregister eingetragenes Nachlassschiff wirksam verpachtet. Der Vertrag besteht beim Nacherbfall fort." (.registeredShip "Schiffsregister S")
private def constructionLease := lease "T2135-registered-ship-under-construction-does-not-qualify"
  "Die Überlassung betrifft ein noch im Bau befindliches Objekt. Die Eintragung im Schiffsbauregister ist ausdrücklich keine Eintragung als Schiff." (.registeredShipUnderConstruction "Schiffsbauregister W")
private def endedLease := lease "T2135-earlier-termination-precludes-special-rules"
  "Der konkrete Vertrag endete nachweislich schon vor dem Nacherbfall." (.parcel "Flur P") .no
private def leaseAtFallOpen := lease "T2135-fortbestand-of-lease-still-open"
  "Die Vermietung durch den Vorerben ist festgestellt. Der konkrete Vertrag könnte vor dem Nacherbfall bereits beendet worden sein." (.parcel "Flur P") .unknown
private def withRequest (id description : String) (received firstExcluded : Tick) (adequate : Evidence := .yes) : Lease.Facts :=
  let f := lease id description
  { f with demands := .recorded ⟨f.estate.matter.link, f.id, "Aufforderung A", f.tenant, f.estate.position.nominee,
    .at received, .yes, adequate, some firstExcluded⟩ 170 .yes }
private def lateNotice := withRequest "T2135-1056-demand-deadline-expired-before-notice"
  "Cem verlangt mit als angemessen festgestellter Erklärungsfrist eine Antwort. Die Kündigung geht beim ersten rechtlich ausgeschlossenen Zeitpunkt t125 zu." 100 125
private def timelyNotice := withRequest "T2135-1056-notice-before-valid-demand-deadline"
  "Die Kündigung geht t125 und damit vor dem ersten rechtlich ausgeschlossenen Zeitpunkt t126 zu." 100 126
private def futureRequest := withRequest "T2135-1056-later-demand-does-not-retroactively-affect-notice"
  "Die Kündigung ist Cem t125 bereits zugegangen, als die Aufforderung t130 eingeht." 130 150
private def simultaneousRequest := withRequest "T2135-1056-order-of-notice-and-tenant-demand-at-same-time-open"
  "Aufforderung und Kündigung tragen beide t125. Die Akte legt keine Reihenfolge fest." 125 142
private def uncertainDemand := withRequest "T2135-1056-adequacy-of-demand-period-open"
  "Die tatsächlich eingegangene Aufforderung ist zugeordnet. Ihre angemessene Frist und die rechtliche Bindung der Kündigung sind offen." 100 125 .unknown
private def waiting (id description : String) (hypothetical : Tick) (legal : Evidence := .yes) : Lease.Facts :=
  let f := lease id description
  { f with cause := .comparableWaiver f.estate.matter.link f.id (.at 90) .yes (some hypothetical) legal }
private def waitingBar := waiting "T2135-1056-notice-too-early-after-legally-comparable-waiver"
  "Für diesen rechtlich dem gesetzlichen Verzichtsfall entsprechenden Übergang ist festgestellt, dass er ohne Verzicht erst bei t140 eingetreten wäre. Die Kündigung geht t125 zu." 140
private def waitingEnds := waiting "T2135-1056-notice-after-hypothetical-ordinary-end"
  "Im rechtlich geprüften und vergleichbaren Verzichtsfall wäre der Übergang ohne Verzicht bereits bei t118 eingetreten. Die Kündigung geht t125 zu." 118

private def query (e : Estate) (p : Provision) (s : String := "Auskunft A") (t : Tick := 61) : Exemptions.Facts × Exemptions.Query :=
  (noRelease e, ⟨p, s, t⟩)
private def namedGrant : Exemptions.Facts × Exemptions.Query :=
  let e := fixture "T2136-express-grant-covers-only-exact-information-demand"
    "Die Anordnung befreit Alin ausdrücklich nur für den bezeichneten Auskunftsvorgang A."
  (grant e .information2127 (.exactSubject "Auskunft A"), ⟨.information2127, "Auskunft A", 61⟩)
private def adjacentGrant : Exemptions.Facts × Exemptions.Query :=
  let e := fixture "T2136-different-demand-is-outside-specified-release"
    "Die ausdrücklich nur auf Auskunft A bezogene Anordnung erfasst die hier geprüfte Auskunft B nicht. Weitere Befreiungstatbestände sind ausdrücklich ausgeschlossen."
  (grant e .information2127 (.exactSubject "Auskunft A"), ⟨.information2127, "Auskunft B", 61⟩)
private def giftGrant : Exemptions.Facts × Exemptions.Query :=
  let e := fixture "T2136-no-testamentary-exemption-of-gift-restriction"
    "Der Erblasser bezeichnet im Testamentswortlaut auch die unentgeltliche Verfügung. § 2136 erfasst § 2113 Absatz 2 auch hier nicht."
  (grant e .gifts2113Two .entireProvision, ⟨.gifts2113Two, "Schenkungsverfügung", 61⟩)
private def releaseMissing : Exemptions.Facts × Exemptions.Query :=
  let f := query (fixture "T2136-incomplete-testament-file-leaves-release-open"
    "Die Befreiung für den bezeichneten Auskunftsvorgang lässt sich mangels vollständiger Testamentsakte nicht abschließend beurteilen.") .information2127
  ({ f.1 with instruction := { f.1.instruction with explicitDossierComplete := .unknown } }, f.2)
private def willForAnotherCase : Exemptions.Facts × Exemptions.Query :=
  let f := query (fixture "T2136-instruction-for-another-testament-leaves-this-case-open"
    "Die abgelegte Befreiungsanordnung ist einem anderen Testament zugeordnet und sagt für diese Position nichts aus.") .information2127
  ({ f.1 with instruction := { f.1.instruction with link := { f.1.instruction.link with testament := "anderes Testament" } } }, f.2)
private def allRemainder : Exemptions.Facts × Exemptions.Query :=
  let e := fixture "T2137-actual-remainder-appointment-covers-specified-statutory-list"
    "Berta ist auf den bei der Nacherbfolge übrig gebliebenen Teil der Erbschaft eingesetzt."
  (remains e, ⟨.investment2119, "Anlage I", 61⟩)
private def freeClause (id description : String) (doubt : Evidence) : Exemptions.Facts × Exemptions.Query :=
  let f := query (fixture id description) .information2127
  ({ f.1 with instruction := { f.1.instruction with freeDispositionClause := .yes, interpretiveDoubt := doubt } }, f.2)
private def freeDoubt := freeClause "T2137-free-clause-and-confirmed-interpretive-doubt"
  "Das Testament enthält das Recht der freien Verfügung. Der rechtlich beurteilte Zweifelsfall des § 2137 liegt vor." .yes
private def freeNoDoubt := freeClause "T2137-free-clause-with-scope-resolved-differently"
  "Die Auslegung ergibt für den konkret bezeichneten Ausschnitt eine eindeutige engere Bedeutung. Der gesetzlich gemeinte Zweifelsfall liegt ausdrücklich nicht vor." .no
private def freeOpen := freeClause "T2137-free-clause-does-not-settle-interpretive-doubt-automatically"
  "Der Wortlaut zur freien Verfügung ist belegt. Die rechtliche Feststellung zum verbleibenden Auslegungszweifel steht aus." .unknown

private def info (r : Exemptions.Facts) (id : String) (prior : Evidence := .unknown) :
    SuccessiveInheritanceProtection.Information.Facts :=
  let e := r.estate
  let k : ProcessKey := ⟨e.matter.link, id, e.holder, e.position.nominee, "bezeichneter Teilumfang"⟩
  ⟨e, k, 61, "Verwaltungsvorgang V3", .yes, .yes,
    some ⟨e.matter.link, e.holder, .information, id, 61, prior⟩,
    some ⟨k, "Auskunftsverlangen", k.successor, k.initial, .at 48, .yes⟩, none⟩
private def previouslyRuledOtherwise : Exemptions.Facts × Exemptions.Query :=
  let e := fixture "T2136-statutory-result-and-previous-evidence-conflict-on-same-demand"
    "Für genau denselben Auskunftsvorgang findet sich neben der konkret zugeordneten Befreiung ein ausdrücklich entgegenstehender Vorbefund."
  (grant e .information2127 (.exactSubject "Auskunft A"), ⟨.information2127, "Auskunft A", 61⟩)

private def securityProceedings : SuccessiveInheritanceProtection.Security.Proceedings :=
  let e := fixture "T2136-express-grant-restricts-new-judicial-withdrawal-without-erasing-procedure"
    "Verurteilung, Anträge und Ablauf der Sicherheitsfrist sind belegt. Die ausdrückliche Befreiung erfasst die Entziehung der Verwaltung für genau dieses Verfahren."
  let k : ProcessKey := ⟨e.matter.link, "Sicherheit S17", e.holder, e.position.nominee, "betroffener Teilumfang"⟩
  let c := "Amtsgericht N"
  let s := fun id who to t => (⟨k, id, who, to, .at t, .yes⟩ : SuccessiveInheritanceProtection.Step)
  ⟨e, k, c, 74, s "Verurteilung rechtskräftig" c k.initial 41, s "Verwaltung statt Sicherheit" k.successor c 58,
    ⟨s "Fristantrag" k.successor c 45, s "Fristbestimmung" c k.initial 51, some 66, .yes⟩, ⟨[], some 89, .yes⟩, .yes⟩

private def releaseForNewOrder : Exemptions.Facts :=
  grant securityProceedings.estate .withdrawal2129 (.exactSubject securityProceedings.key.id)

private def selectedReturn (id description : String) (present : Evidence) (observedAt : Tick := 90) : LimitedReturn.Facts :=
  let e := fixture id description
  let a := asset e "Sache P" .movable 49
  ⟨e, a, remains e, some ⟨e.matter.link, a.id, a.extent, e.holder, observedAt, present⟩⟩
private def remainingReturn := selectedReturn "T2138-remaining-item-returned-under-remainder-rule"
  "Der konkrete Gegenstand ist beim Nacherbfall noch beim Vorerben vorhanden. Die verbleibende Herausgabepflicht gilt trotz der auf den Restnachlass bezogenen Anordnung." .yes
private def missingReturn := selectedReturn "T2138-absent-item-and-exact-expense-reimbursement-bar"
  "Für den beim Nacherbfall nicht mehr beim Vorerben vorhandenen Gegenstand entfällt die Herausgabepflicht aus § 2138. Die Erstattung der belegten Verwendung auf ihn ist dementsprechend gesperrt." .no
private def wrongTimeReturn := selectedReturn "T2138-later-inventory-does-not-establish-presence-at-fall"
  "Die Akte beschreibt den Verbleib der Sache bei t104. Für den maßgeblichen Nacherbfall bei t90 bleibt er offen." .yes 104
private def onlyExpressReturn : LimitedReturn.Facts :=
  let f := selectedReturn "T2138-explicit-ordinary-surrender-exemption-is-not-remainder-clause"
    "Die Anordnung befreit ausdrücklich von § 2130 für diese Sache. Eine Restnachlasseinsetzung oder vergleichbare Zweifelsregel liegt nicht vor." .yes
  { f with release := grant f.estate .surrender2130 (.exactSubject f.property.id) }
private def causalBarOpen := selectedReturn "T2138-absent-item-with-causal-expense-bar-still-open"
  "Die Sache ist beim Nacherbfall nicht mehr vorhanden. Die rechtliche Zuordnung des Entfalls der Rückgabe zur konkreten Verwendung ist nicht abgeschlossen." .no
private def expense (f : LimitedReturn.Facts) (causal : Evidence := .yes) : LimitedReturn.Expense :=
  ⟨⟨"Ausgabe L", f.estate, f.property, 49, .yes, .furtherPreservation .yes .yes,
    .initialHeirsOwn "Konto Alin" .yes, .at 53, .yes⟩, causal⟩
private def olderReturn (f : LimitedReturn.Facts) : SuccessiveInheritanceProtection.Surrender.Facts :=
  let e := f.estate
  ⟨e, ⟨e.matter.link, "Herausgabe H", e.holder, e.position.nominee, "bezeichneter Teilumfang"⟩,
    { f.property with fromEstateAt := e.fall }, .unclear, none⟩

private def damages (id description : String) (kind : AssetKind := .movable) : Damages.Facts :=
  let e := fixture id description
  let a := asset e "Sache X" kind 45
  { estate := e, id := "Schadensersatz K", subject := .asset a, action := "Verfügung V", liableHolder := e.holder,
    claimant := e.position.nominee, reach := .under2137 (remains e),
    loss := some ⟨e.matter.link, "Schadensersatz K", "Verfügung V", a.id, a.extent, e.position.nominee, .at 95, .yes, some 500, .yes⟩ }
private def gifted (id description : String) (kind : AssetKind := .movable) : Damages.Facts :=
  let f := damages id description kind
  let a := asset f.estate "Sache X" kind 45
  let s : SuccessiveInheritanceAssets.Disposition.Scope :=
    ⟨f.estate, a, f.action, "Cem", "Erworbenes Recht R", "eingetragenes Recht R", "Beschränkung B", .at 45, .yes, .yes, .yes⟩
  let g : SuccessiveInheritanceAssets.Disposition.Facts := {
    scope := s
    consideration := .gratuitous .yes
    qualifiesAsGiftForException := .yes
    moralDuty := .no
    decency := .no
    approval := .examinedNone .yes
    protection := .ruledOut .yes }
  { f with gift := some g }
private def giftWrong := gifted "T2138-disposition-against-gift-restriction-causes-proven-loss"
  "Die konkrete unentgeltliche Verfügung überschreitet § 2113 Absatz 2. Die Schenkungsausnahme und eine Zustimmung sind geprüft ausgeschlossen, der dadurch entstandene Schaden ist konkret festgestellt."
private def giftMoral : Damages.Facts :=
  let f := gifted "T2138-qualifying-moral-duty-gift-is-outside-damage-ground"
    "Die geprüfte Schenkung entspricht im ausgewiesenen Umfang einer sittlichen Pflicht."
  { f with gift := f.gift.map (fun g => { g with moralDuty := .yes }) }
private def giftProtected : Damages.Facts :=
  let f := gifted "T2138-protected-ship-acquirer-independent-of-vorerbe-personal-liability"
    "Der Erwerber des Nachlassschiffs ist nach den belegten Voraussetzungen des Schiffsregisterschutzes geschützt. Dem Nacherben entsteht gerade aus der unzulässigen Beeinträchtigung ein nachgewiesener Schaden." (.registeredShip "Schiffsregister S")
  { f with gift := f.gift.map fun g =>
      let r : SuccessiveInheritanceAssets.Disposition.ShipReliance :=
        ⟨f.estate.matter.link, "Schiffsregister S", f.subject.id, f.action, g.scope.otherParty, g.scope.registeredRight,
          g.scope.restrictionId, f.claimant, .yes, .yes, .yes, .at 41, .at 42, some 42, .no, .no⟩
      { g with protection := .ship r } }
private def giftEarlyLoss : Damages.Facts :=
  let f := gifted "T2138-causal-injury-cannot-precede-the-designated-disposition"
    "Der als Folge dieser Verfügung geltend gemachte Schaden ist auf t40 und damit vor dem angeblich verursachenden Vorgang bei t45 datiert."
  { f with loss := f.loss.map (fun d => { d with injury := .at 40 }) }
private def reduction (id description : String) (intent causal : Evidence) : Damages.Facts :=
  let f := damages id description
  { f with
    reduction := some ⟨f.estate.matter.link, f.action, f.subject, f.liableHolder, f.claimant, .at 45, .yes, intent⟩
    loss := f.loss.map (fun d => { d with actualLossExactlyCausedByThisAct := causal }) }
private def intentional := reduction "T2138-deliberate-reduction-with-actual-proven-loss"
  "Die Erbschaft wurde durch den bezeichneten Vorgang tatsächlich vermindert. Die konkret nachgewiesene Absicht war die Benachteiligung der Nacherbin. Der bezifferte kausale Schaden ist festgestellt." .yes .yes
private def aggregateReduction : Damages.Facts :=
  let f := reduction "T2138-deliberate-reduction-in-aggregate-without-separate-property"
    "Die nachgewiesene Übernahme einer Verbindlichkeit mindert im bezeichneten Umfang den Nachlass mit Benachteiligungsabsicht. Eine einzelne betroffene Sache ist nicht feststellbar." .yes .yes
  let scope : Damages.Subject := .estatePortion f.estate.matter.link "Nachlassanteil H" "Vermögensminus aufgrund der Verbindlichkeit V" .yes
  { f with
    subject := scope
    reduction := f.reduction.map (fun r => { r with affected := scope })
    loss := f.loss.map (fun d => { d with subject := scope.id, extent := scope.extent }) }
private def missingDamageAmount : Damages.Facts :=
  let f := reduction "T2138-replacement-ground-established-with-damage-amount-open"
    "Absichtliche Verminderung und kausal verursachter ersatzfähiger Schaden stehen fest. Seine Höhe ist noch nicht ermittelt." .yes .yes
  { f with loss := f.loss.map (fun d => { d with amount := none, amountLegallyDetermined := .unknown }) }
private def lossNotSought := reduction "T2138-ordinary-decrease-with-benachteilungsabsicht-excluded"
  "Der Vorgang mindert den Nachlass. Eine Absicht, die Nacherbin zu benachteiligen, ist nachweislich ausgeschlossen." .no .yes
private def harmOpen := reduction "T2138-intent-alone-with-open-legal-causation"
  "Eine absichtliche Nachlassverminderung ist festgestellt. Die rechtliche Zurechnung des Schadens ist ungeklärt." .yes .unknown
private def reachOpen : Damages.Facts :=
  let f := reduction "T2138-reach-of-personal-damages-outside-2137-open"
    "Verminderung und Schaden sind geprüft. Ob § 2138 Absatz 2 auf diese Stellung außerhalb des belegten § 2137-Falls anzuwenden ist, bleibt offen." .yes .yes
  { f with reach := .unclear }

private def queryStatus (x : Exemptions.Facts × Exemptions.Query) : Evidence :=
  status (x.1.applies x.2.provision x.2.subject x.2.atTime)

theorem fruit_value_share_requires_benefit_impairment_and_no_restoration_allocation :
    status fruitShare.retainsValue = .yes ∧ status fruitShare.retentionExcluded = .no ∧
    status fruitRestoration.retainsValue = .no ∧ status fruitRestoration.retentionExcluded = .yes ∧
    status fruitNoLoss.retentionExcluded = .yes ∧ status fruitRestorationUnknown.retainsValue = .unknown ∧
    status fruitRestorationUnknown.retentionExcluded = .unknown ∧
    status (fruitEmergency .yes).retainsValue = .yes ∧ status (fruitEmergency .unknown).retainsValue = .unknown ∧
    status fruitEmergencyAfter.qualifyingHarvest = .no ∧
    status fruitExempt.qualifyingHarvest = .yes ∧ status fruitExempt.retentionExcluded = .no := by decide

theorem actual_personal_use_creates_timed_value_replacement_separately_from_any_further_fault :
    status useValue.owesValueReplacement = .yes ∧ status useValue.amountScoped = .yes ∧
    status useBeforeFall.actualOwnUse = .yes ∧ status useBeforeFall.owesValueReplacement = .no ∧
    status useNeedsValue.owesValueReplacement = .yes ∧ status useNeedsValue.amountScoped = .unknown ∧
    status useNotPersonal.owesValueReplacement = .no ∧
    status useExempt.owesValueReplacement = .no ∧ status useExempt.actualOwnUse = .yes := by decide

theorem continuation_covers_land_and_registered_ships_and_requires_actual_contract_at_fall :
    status landLease.contractAtFall = .yes ∧ status landLease.validNotice = .yes ∧
    status shipLease.contractAtFall = .yes ∧ status constructionLease.contractAtFall = .no ∧
    status endedLease.contractAtFall = .no ∧ status leaseAtFallOpen.contractAtFall = .unknown := by decide

theorem demand_deadline_statutory_notice_and_analogous_waiting_date_are_separate :
    status lateNotice.validNotice = .no ∧ status timelyNotice.validNotice = .yes ∧
    status futureRequest.validNotice = .yes ∧ status simultaneousRequest.validNotice = .unknown ∧
    status uncertainDemand.validNotice = .unknown ∧ status waitingBar.validNotice = .no ∧
    status waitingEnds.validNotice = .yes ∧
    status ({ timelyNotice with notice := timelyNotice.notice.map fun n => { n with statutoryNoticePeriodMet := .no } } : Lease.Facts).validNotice = .no := by decide

theorem statutory_catalog_binds_express_grants_to_specific_legal_scope :
    queryStatus namedGrant = .yes ∧ queryStatus adjacentGrant = .no ∧ queryStatus giftGrant = .no ∧
    queryStatus releaseMissing = .unknown ∧ queryStatus willForAnotherCase = .unknown ∧
    status (namedGrant.1.applies .lease2135 "Vertrag X" 61) = .no ∧
    status (namedGrant.1.applies .liability2138 "Schadensersatz K" 95) = .no := by decide

theorem earlier_information_rule_preserves_distinct_claims_and_reports_conflict_on_same_claim :
    status (EarlierRules.information namedGrant.1 (info namedGrant.1 "Auskunft A")).right = .no ∧
    status (EarlierRules.information namedGrant.1 (info namedGrant.1 "Auskunft B")).right = .yes ∧
    status (EarlierRules.information previouslyRuledOtherwise.1 (info previouslyRuledOtherwise.1 "Auskunft A" .no)).right = .disputed ∧
    status (EarlierRules.information namedGrant.1 (info adjacentGrant.1 "Auskunft A" .no)).right = .yes := by decide

theorem prior_security_title_and_exemption_from_new_withdrawal_are_separate :
    status (securityProceedings.mayOrderAt 74) = .yes ∧
    status (EarlierRules.prospectiveWithdrawalEffect releaseForNewOrder securityProceedings 74) = .no ∧
    status (EarlierRules.prospectiveWithdrawalEffect (noRelease securityProceedings.estate) securityProceedings 74) = .yes := by decide

theorem remainder_covers_all_listed_rules_and_free_disposition_needs_proven_doubt :
    ([.property2113One, .capital2114, .deposit2116, .registration2117, .note2118, .investment2119,
      .management2123, .information2127, .security2128, .withdrawal2129, .surrender2130, .care2131, .fruits2133, .value2134]
      : List Provision).all (fun p => (allRemainder.1.applies p "genau erfasster Teil" 61).established) = true ∧
    status (allRemainder.1.applies .gifts2113Two "Schenkung G" 61) = .no ∧
    queryStatus freeDoubt = .yes ∧ queryStatus freeNoDoubt = .no ∧ queryStatus freeOpen = .unknown := by decide

theorem remainder_and_expense_bridges_use_same_asset_scope_and_causally_limited_return :
    status remainingReturn.returnOwed = .yes ∧ status missingReturn.noReturnUnderLimit = .yes ∧
    status wrongTimeReturn.returnOwed = .unknown ∧ status onlyExpressReturn.returnOwed = .no ∧
    status (remainingReturn.withEarlierReturn (olderReturn remainingReturn)).remainingAtFall = .yes ∧
    status (onlyExpressReturn.withEarlierReturn (olderReturn onlyExpressReturn)).remainingAtFall = .no ∧
    status (missingReturn.reimbursementBarred (expense missingReturn)) = .yes ∧
    status (causalBarOpen.reimbursementBarred (expense causalBarOpen .unknown)) = .unknown ∧
    status (SurrenderEvidence.permits (missingReturn.expenseEvidence (expense missingReturn)) (expense missingReturn).purpose) = .no ∧
    status (SurrenderEvidence.permits (remainingReturn.expenseEvidence (expense remainingReturn)) (expense remainingReturn).purpose) = .yes := by decide

theorem personal_gift_liability_distinct_from_traffic_protection_and_moral_duty_exception :
    status giftWrong.giftDamages = .yes ∧ status giftMoral.giftDamages = .no ∧
    status giftProtected.giftDamages = .yes ∧
    status (giftProtected.gift.elim Guard.bottom (·.thirdPartyProtected)) = .yes ∧
    status (giftProtected.gift.elim Guard.bottom (·.ineffectiveAtFall true)) = .no ∧
    status giftEarlyLoss.giftDamages = .no := by decide

theorem deliberate_reduction_requires_specific_intent_causal_loss_and_qualified_reach :
    status intentional.intentionalDamages = .yes ∧ status intentional.amountScoped = .yes ∧
    status aggregateReduction.intentionalDamages = .yes ∧ status aggregateReduction.giftDamages = .unknown ∧
    status missingDamageAmount.intentionalDamages = .yes ∧ status missingDamageAmount.amountScoped = .unknown ∧
    status ({ intentional with loss := intentional.loss.map fun d => { d with amount := some 0 } } : Damages.Facts).amountScoped = .disputed ∧
    status lossNotSought.intentionalDamages = .no ∧ status harmOpen.intentionalDamages = .unknown ∧
    status reachOpen.intentionalDamages = .unknown := by decide

private def interpretQuery (r : Exemptions.Facts × Exemptions.Query) (prior : Evidence := .unknown) : List (Branch String) :=
  r.1.findings r.2 ++ if r.2.provision != .information2127 then [] else
    (EarlierRules.information r.1 (info r.1 r.2.subject prior)).findings

def cases : List PackageCase :=
  [fruitShare, fruitRestoration, fruitNoLoss, fruitRestorationUnknown, fruitEmergency .yes, fruitEmergency .unknown,
      fruitEmergencyAfter, fruitExempt].map (fun f => output f.estate f.findings [
    "Früchteigenschaft, ordnungsmäßige Wirtschaft und bewertete Teilbeträge sind gesonderte Rechts- und Fallprämissen."]) ++
  [useValue, useBeforeFall, useNeedsValue, useNotPersonal, useExempt].map (fun f => output f.estate f.findings [
    "Eigenverwendung, Gegenstandswert, Nacherbfall und zusätzliche Verschuldenshaftung beantworten unterschiedliche Fragen."]) ++
  [landLease, shipLease, constructionLease, endedLease, leaseAtFallOpen, lateNotice, timelyNotice, futureRequest, simultaneousRequest,
      uncertainDemand, waitingBar, waitingEnds].map (fun f => output f.estate f.findings [
    "Die gesetzlichen Kündigungsfristen und die Angemessenheit der aufgegebenen Erklärungsfrist sind gesondert rechtlich eingeordnet.",
    "§ 1056 Absatz 1 bindet die einzelnen Mietforderungen, Sicherheiten oder sonstigen Folgen an deren eigene Voraussetzungen."]) ++
  [namedGrant, adjacentGrant, giftGrant, releaseMissing, willForAnotherCase,
      allRemainder, freeDoubt, freeNoDoubt, freeOpen].map (fun r => output r.1.estate (interpretQuery r) [
    "Der dokumentierte Testamentsinhalt ist auf diese Rechtsstellung, Vorschrift und den bezeichneten sachlichen Umfang bezogen."]) ++
  [output previouslyRuledOtherwise.1.estate (interpretQuery previouslyRuledOtherwise .no)
    ["Beide rechtlichen Vorbefunde beziehen sich auf dieselbe Auskunft und widersprechen sich."],
   output securityProceedings.estate
    (releaseForNewOrder.findings ⟨.withdrawal2129, securityProceedings.key.id, 74⟩ ++
      [branch "2136-exemption-reviewed-before-new-administration-withdrawal" securityProceedings.key.id
        "Die vorbereitete Anordnung kann im geprüften Umfang zur Verlustwirkung nach § 2129 führen."
        [explicitId] (EarlierRules.prospectiveWithdrawalEffect releaseForNewOrder securityProceedings 74) (some 74)])
    ["Die Befreiung wird bei der möglichen Verlustwirkung einer neuen Entziehung berücksichtigt. Die Bestandswirkung eines früheren Gerichtsbeschlusses hat eine eigene Prüfung."]] ++
  [(remainingReturn, .yes), (missingReturn, .yes), (wrongTimeReturn, .yes), (onlyExpressReturn, .yes),
      (causalBarOpen, .unknown)].map (fun (f, causal) => output f.estate
    (f.findings (some (expense f causal)) ++ (f.withEarlierReturn (olderReturn f)).findings) [
      "Verglichen werden der tatsächliche Verbleib zum Nacherbfall, der Anwendungsbereich der Beschränkung und ihre Folge für die konkret bezeichnete Verwendung."]) ++
  [giftWrong, giftMoral, giftProtected, giftEarlyLoss, intentional, aggregateReduction, missingDamageAmount, lossNotSought, harmOpen, reachOpen].map (fun f => output f.estate
    (f.findings ++ f.gift.elim [] (·.findings)) [
      "Dingliche Drittwirkung, persönliche Verbindlichkeit, rechtswidriger Auslöser, kausaler Schaden und Betrag haben eigene Befunde."])

end Examples

def package : Package := ⟨"successive-inheritance-exemptions", "BGB §§ 2133–2138 · Fruchtbezug, Eigenverwendung, Miet- und Pachtverhältnis, Befreiung und Restnachlass", Examples.cases⟩

end GermanLegalLean.BGB.SuccessiveInheritanceExemptions
