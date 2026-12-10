import GermanLegalLean.Statutes.BGB.RelativeCommunityDisclosure

namespace GermanLegalLean.BGB.RelativeCommunityDisclosureCases

open RelativeCommunityDisclosure
open RelativeSupport (Review Kinship NeedReview Measured)
open AccountingAndSwornStatements (Inventory AffidavitRef AffidavitCase AmendmentCase CourtAmendmentOrder
  CareReview Demand DocumentEvent ProtocolRecord SwornAct TakingCost CostCase)
open PerformanceBreach (Occurrence Record)
open MarriageImpediments (Key)

private def claimant : RelativeSupport.Key := ⟨"Unterhaltsakte S15","Tilo Klein","Ben Klein","Versorgung V41"⟩
private def assessed : Review := ⟨claimant,800,860,.yes⟩
private def kin : Kinship :=
  ⟨assessed.context,{
    first := claimant.creditor
    second := claimant.debtor
    straightPath := ⟨claimant.creditor,[⟨claimant.debtor,.yes⟩]⟩,noStraightLine := .no,mediatingPathVerified := .yes}⟩
private def incomes (r : Review) (value : Nat) : Measured := ⟨r.context,value,.yes⟩
private def need (r : Review) : NeedReview :=
  ⟨r.context,incomes r 79000,incomes r 18000,incomes r 0,incomes r 0,none,.unknown,.unknown⟩
private def marriage : Key := ⟨"Ehe L35",claimant.debtor,"Simone Eis"⟩
private def community : Community := ⟨assessed.context,marriage,marriage.second,"Gesamtgut T52",.known 330,.known 460,.yes,.yes⟩
private def pool : PoolValue := ⟨assessed.context,community.pool,incomes assessed 2700000,.yes⟩
private def otherCase : RelativeSupport.Key := ⟨"Unterhaltsakte R56","Oma Lea Eis",marriage.second,"Unterhalt QE5"⟩
private def otherReview : Review := ⟨otherCase,800,860,.yes⟩
private def otherKin : Kinship := ⟨otherReview.context,{
    first := otherCase.creditor
    second := otherCase.debtor
    straightPath := ⟨otherCase.debtor,[⟨otherCase.creditor,.yes⟩]⟩,noStraightLine := .no,mediatingPathVerified := .yes}⟩
private def other : AnotherSide := ⟨community.pool,otherReview,otherKin,need otherReview,.yes⟩
private def ended := {community with stillLivingInThisSpecificGueterCommunityAtTheClaimedTime := .no}
private def early := {community with communityBegan := .known 180}
private def notNeedy : AnotherSide := {other with otherNeed := {other.otherNeed with earningsFromLabor := incomes otherReview 80000}}

private def income : Inquiry := ⟨claimant,claimant.creditor,claimant.debtor,.income,"Einkünfte August I34"⟩
private def assets : Inquiry := ⟨claimant,claimant.debtor,claimant.creditor,.assets,"Vermögensbestand X28"⟩
private def received (domain : Inquiry) (name : String) (t : Tick) : Receipt := ⟨domain,name,.known t,.yes⟩
private def first : Disclosure := ⟨income,received income "Auskunftsverlangen C9" 520,.yes,.noPriorDisclosureForThisScope .yes⟩
private def retrospectivelyNecessary : Disclosure := {first with receipt.received := .known 810}
private def afterEvaluation : Disclosure := {first with receipt.received := .known 865}
private def reciprocal : Disclosure := ⟨assets,received assets "Gegenrichtung Vermögensverlangen B7" 530,.yes,.noPriorDisclosureForThisScope .yes⟩
private def sameNameIncome : Disclosure := {reciprocal with
  inquiry := {assets with topic := .income}
  receipt := received {assets with topic := .income} "Einkommensakte gleicher Kennung" 530}
private def previous : PriorDisclosure := ⟨income,"Frühere Auskunft Q31",.known 470,.yes,700,.yes,.unknown,[],.yes⟩
private def second : Disclosure := {first with history := .prior previous}
private def atBoundary : Disclosure := {second with receipt.received := .known 700}
private def changed : Development := ⟨income,"Entgeltanstieg J33",.substantiallyHigherIncome,510,.yes,.unknown⟩
private def gained : Development := {changed with reference := "Vermögenserwerb Q29",kind := .furtherAssets}
private def earnsMore : Disclosure := {second with history := .prior {previous with changes := [changed]}}
private def acquired : Disclosure := {second with history := .prior {previous with changes := [gained]}}
private def incomplete : Disclosure := {second with history := .prior {previous with
  changes := [{changed with crediblyDemonstratedByNewRequestForThisPerson := .no}]
  noFurtherCrediblyEstablishedChange := .unknown}}
private def contradicted : Disclosure := {second with history := .prior {previous with
  changes := [changed,{changed with crediblyDemonstratedByNewRequestForThisPerson := .no}]}}
private def contradictoryDates : Disclosure := {second with history := .prior {previous with
  changes := [gained,{gained with occurredAt := 450}]}}
private def anotherSufficientChange : Disclosure := {second with history := .prior {previous with
  changes := [gained,{gained with occurredAt := 450},changed]}}
private def certificate : VoucherDemand :=
  ⟨received income "Einkommensbeleg A17" 523,"Arbeitgeberbescheinigung E35",.yes,.presentDisclosure⟩
private def olderEvidence : VoucherDemand := {certificate with basis := .stillOwedEarlier "Altes Belegverlangen P16" .yes}
private def assetsVoucher : VoucherDemand := {certificate with receipt.inquiry := assets}

private def dated (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def selected (a : α) : Record α := ⟨some a,.yes⟩
private def ref : AffidavitRef := ⟨assets.dutyKey,.inventory,"Vermögensverzeichnis V5"⟩
private def submission : DocumentEvent := ⟨ref.key,ref.document,ref.key.obligated,ref.key.entitled,
  dated "Verzeichnis vorgelegt B31" 580,.yes,.yes,.yes,.no⟩
private def listing : Inventory := ⟨ref.key,820,.yes,.yes,.no,.yes,selected submission⟩
private def care : CareReview := ⟨ref,.inventory,.yes⟩
private def oathDemand : Demand := ⟨ref,ref.key.entitled,ref.key.obligated,dated "Versicherung verlangt A55" 650,.yes⟩
private def affidavit : AffidavitCase := ⟨ref,820,.inventory listing,selected care,.no,selected oathDemand⟩
private def order : CourtAmendmentOrder := ⟨ref,"Änderung O17","Amtsgericht",dated "Beschluss P29" 677,.yes⟩
private def alteration : AmendmentCase := ⟨affidavit,order.court,order.candidate,.yes,.yes,selected order⟩
private def protocol : ProtocolRecord := ⟨ref,"Versicherung S7",order.court,dated "Protokoll L6" 691,.inProtocol .yes⟩
private def actual : SwornAct := ⟨ref,protocol.statement,ref.key.obligated,protocol.court,
  dated "Versicherung tatsächlich aufgenommen" 690,.yes,.yes,protocol⟩
private def fee : TakingCost := ⟨ref,actual.statement,actual.court,dated "Abnahmekosten C5" 700,.yes,some 5600⟩
private def costs : CostCase := ⟨affidavit,selected actual,selected fee⟩
private def bridge : InventoryBridge := ⟨listing,some affidavit,some alteration,some costs,.unknown⟩
private def minor : InventoryBridge := {bridge with affidavit := some {affidavit with matterOfMinorImportance := .yes}}
private def wrongFee : InventoryBridge := {bridge with
  costs := some {costs with fees := selected {fee with responsibleAuthority := "Andere Abnahmestelle"}}}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 50000
set_option maxHeartbeats 275000000

theorem all_joint_assets_and_the_concurrently_needy_other_side_are_bound_to_the_same_actual_community :
    (community.applies kin assessed).established ∧ pool.cents community kin assessed = some 2700000 ∧
    (other.applies community kin (need assessed) assessed).established ∧
    (notNeedy.applies community kin (need assessed) assessed).established false ∧
    (ended.applies kin assessed).established false ∧ disputed (early.applies kin assessed) ∧
    ({pool with pool := "Fremde Gesamtgutsmasse"}.cents community kin assessed) = none :=
  by decide

theorem information_needed_to_ascertain_the_right_or_duty_flows_in_both_directions_and_vouchers_follow_income :
    (first.owed kin assessed).established ∧ (reciprocal.owed kin assessed).established ∧
    (retrospectivelyNecessary.owed kin assessed).established ∧ (afterEvaluation.owed kin assessed).established false ∧
    ({first with necessaryToDetermineTheConcreteSupportRightOrDuty := .no}.owed kin assessed).established false ∧
    (certificate.owed first kin assessed).established ∧ (assetsVoucher.owed reciprocal kin assessed).established false ∧
    (certificate.owed second kin assessed).established false ∧ (olderEvidence.owed second kin assessed).established :=
  by decide

theorem repeat_cutoff_is_assessed_when_received_and_the_two_credible_changes_are_independent :
    (second.owed kin assessed).established false ∧ (atBoundary.owed kin assessed).established ∧
    (earnsMore.owed kin assessed).established ∧ (acquired.owed kin assessed).established ∧
    openTest (incomplete.owed kin assessed) ∧ disputed (contradicted.owed kin assessed) ∧
    disputed (contradictoryDates.owed kin assessed) ∧ (anotherSufficientChange.owed kin assessed).established ∧
    ({second with history := .prior {previous with cutoffLegallyCalculatedForThisDisclosure := .unknown,changes := [gained]}}.owed kin assessed).established :=
  by decide

theorem corresponding_inventory_oath_judicial_approval_and_actual_costs_use_the_same_file :
    (bridge.scope reciprocal kin assessed).established ∧ (bridge.owesOath reciprocal kin assessed).established ∧
    (bridge.court reciprocal kin assessed).1.established ∧ (bridge.court reciprocal kin assessed).2.established ∧
    (bridge.actualCosts reciprocal kin assessed).established ∧
    (minor.owesOath reciprocal kin assessed).established false ∧
    (wrongFee.actualCosts reciprocal kin assessed).established false ∧ openTest (bridge.scope first kin assessed) ∧
    openTest (bridge.scope sameNameIncome kin assessed) ∧
    (reciprocal.rules kin assessed none (some bridge)).any (fun row =>
      row.id == "lineal-relatives-corresponding-effective-court-correction" && row.eventAt == some 677) ∧
    (reciprocal.rules kin assessed none (some bridge)).any (fun row =>
      row.id == "lineal-relatives-corresponding-affidavit-costs-actually-incurred" && row.eventAt == some 700) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"VERWANDTENMASSSTAB-" ++ name,story,results,some 860,[],[]⟩

def cases : List PackageCase := [
  demo "GESAMTGUT-UND-ZWEI-BEDUERFTIGE-SEITEN"
    "Eine aktuelle Gütergemeinschaft mit Gesamtgut in Höhe von 27.000 Euro wird bei Verwandtenunterhalt wie dem verpflichteten Ehegatten zugehörig behandelt. Die gleichzeitige Bedürftigkeit auf der anderen Seite löst einen Verwandtschaftsvergleich aus. Ende, anachronistische Entstehung und ausreichende Mittel auf der anderen Seite sind Gegenfälle."
    (community.rules kin (need assessed) assessed (some pool) (some other) ++
      community.rules kin (need assessed) assessed (some pool) (some notNeedy) ++ ended.rules kin (need assessed) assessed ++
      early.rules kin (need assessed) assessed),
  demo "EINKUENFTE-VERMOEGEN-UND-BELEGE"
    "Einkommens- und Vermögensauskunft ist im konkret erforderlichen Umfang auch in umgekehrter Rollenverteilung möglich. Arbeitgeberbelege betreffen die Einkommenshöhe. Eine schon bestehende Belegpflicht kann trotz eingeschränkter neuer Auskunft fortgelten."
    (first.rules kin assessed (some certificate) ++ retrospectivelyNecessary.rules kin assessed ++
      afterEvaluation.rules kin assessed ++ reciprocal.rules kin assessed (some assetsVoucher) ++
      second.rules kin assessed (some certificate) ++ second.rules kin assessed (some olderEvidence)),
  demo "ERNEUTE-AUSKUNFT-VOR-ODER-AB-ZWEI-JAHREN"
    "Vor Ablauf der rechtlich ermittelten zwei Jahre trägt entweder glaubhaft wesentlich höheres Einkommen oder weiterer Vermögenserwerb. Unvollständige oder entgegenstehende Feststellungen zur gleichen Veränderung bleiben sichtbar."
    ([second,atBoundary,earnsMore,acquired,incomplete,contradicted,contradictoryDates,anotherSufficientChange].flatMap (·.rules kin assessed)),
  demo "VERZEICHNIS-VERSICHERUNG-GERICHT-UND-KOSTEN"
    "Das Bestandsverzeichnis, begründete Zweifel, eine eidesstattliche Versicherung, der Gerichtsakt und die konkret später entstandenen Kosten sind an dieselbe Auskunftsakte gebunden. Geringfügigkeit und Kosten einer fremden Abnahmestelle sind Gegenfälle."
    ([bridge,minor,wrongFee].flatMap (fun archive => reciprocal.rules kin assessed none (some archive)))]

def package : Package := ⟨"relative-community-disclosure","Gesamtgut und gegenseitige Auskunft nach §§ 1604–1605 BGB",cases⟩

end GermanLegalLean.BGB.RelativeCommunityDisclosureCases
