import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipDissolutionGroundsCases

open PartnershipFormationAndSeat (Company Ref Registration)
open PartnershipDissolutionGrounds
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩

private def organization (asOf : Tick := 900) : Company :=
  let ref : Ref := ⟨"Fährhof GbR","Vertrag Fährhof vom 2. März"⟩
  let foundation := event "Wirksamer Abschluss des Fährhofvertrags F1" 100
  ⟨⟨ref,foundation,["Adler GmbH","Brücke GmbH"],"Hof reparieren und übergeben",asOf,.yes,.yes,.yes⟩,
    .found (some ⟨ref,foundation,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

private def point (id : String) (time : Tick) : CompanyEvent := ⟨(organization 900).formation.ref,event id time,.unknown⟩
private def duration : Expiration := ⟨point "Ablauf der rechtlich bestimmten dreijährigen Dauer" 310,"Laufzeitklausel § 4",.yes⟩
private def opening : Opening := ⟨point "Insolvenzeröffnung im Verfahren 7 IN 55" 280,"Insolvenzgericht Hafen",
  "7 IN 55",(organization 900).formation.ref,.yes⟩
private def termination : Termination := ⟨point "Wirksamwerden des zugeordneten Kündigungsschreibens K7" 260,"K7","Adler GmbH",.entireCompany,.yes⟩
private def vote : Resolution := ⟨point "Wirksam gefasster Auflösungsbeschluss B8" 290,"B8",.yes⟩
private def purpose : PurposeState := ⟨point "Geprüfter Stand P8" 240,"Hof reparieren und übergeben",.yes,.yes,.no⟩

private def corporations (time : Tick) : PartnerStructure :=
  ⟨⟨(organization 900).formation.ref,time,[⟨"Adler GmbH",.legalEntity,.yes,.yes⟩,⟨"Brücke GmbH",.legalEntity,.yes,.yes⟩],.yes⟩,[]⟩

private def withDirectNatural (time : Tick) : PartnerStructure :=
  let r := corporations time
  {r with outer.members := ⟨"Clara",.naturalPerson,.yes,.yes⟩ :: r.outer.members}

private def withIntermediate (time : Tick) (hasNatural : Evidence := .yes) : PartnerStructure :=
  let r := corporations time
  let nested : Ref := ⟨"Hafen OHG","Hafen-Gesellschaftsvertrag K7"⟩
  let partner : Member := ⟨nested.company,.capablePartnership nested,.yes,.yes⟩
  let outer := {r.outer with members := partner :: r.outer.members}
  ⟨outer,[⟨nested,time,[⟨"Clara",.naturalPerson,.yes,hasNatural⟩,⟨"Nord GmbH",.legalEntity,.yes,.yes⟩],.yes⟩]⟩

private def unboundNatural (p : PartnerStructure) : PartnerStructure :=
  {p with outer.members := ⟨"",.naturalPerson,.yes,.yes⟩ :: p.outer.members}

private def alienCompanyLink (p : PartnerStructure) : PartnerStructure :=
  {p with outer.members := ⟨"Teilhaber OHG",.capablePartnership ⟨"Fremd OHG","Fremdvertrag"⟩,.yes,.yes⟩ :: p.outer.members}

private def insufficient : InsufficientAssets := ⟨point "Ablehnungsbeschluss 7 IN 22" 200,"Beschluss 22","7 IN 22","Insolvenzgericht Hafen",
  (organization 900).formation.ref,point "Rechtskraft desselben Beschlusses am 2. Juli" 235,.yes,.yes,.yes,.unknown,.yes⟩

private def erased : Deletion :=
  let ref := (organization 900).formation.ref
  let start : Registration := ⟨ref,.society,"Amtsgericht Hafen","GsR 26",event "Eintragung GsR 26" 120,.yes,.found 250,.yes,.yes,.unknown⟩
  ⟨point "Vollzogene Löschung von GsR 26" 250,start,"Amtsgericht Hafen","Verfügung 26 L",.yes,.yes,.unknown,
    .found ⟨ref,250,.yes,[⟨"Adler GmbH",.yes⟩,⟨"Brücke GmbH",.yes⟩]⟩⟩

private def furtherCause : AdditionalGround := ⟨point "Tatsächlicher Tod von Clara" 320,"§ 11 des Fährhofvertrags",
  .death "Clara" .yes,.yes,.yes⟩

private def case (name description : String) (claim : GroundEvidence) (asOf : Tick := 900) : PackageCase :=
  let g := claim.evaluate (organization asOf)
  let scope := g.id.company.company ++ " · " ++ g.id.event
  let why := g.id.ground.source
  let grounds : Branch String := ⟨"729-company-is-dissolved-on-this-ground",[why],scope,
    "Die rechtsfähige Gesellschaft ist aus genau diesem Grund aufgelöst.",g.conditions,g.time⟩
  let exception := claim.exception (organization asOf)
  let prerequisite (id answer : String) (guard : Guard) : Branch String :=
    ⟨id,[why],scope,answer,guard,none⟩
  let supplemental := match claim with
    | .finalRefusal d _ => [prerequisite "729-not-covered-insolvency-costs-and-exceptions-are-reviewed"
        "Die prognostizierte unzureichende Kostendeckung und die Voraussetzungen des § 26 Abs. 1 InsO sind gesondert für diese Ablehnung festgestellt."
        (d.refusalPrerequisites (organization asOf))]
    | .deletion d p => [prerequisite "729-company-and-personally-liable-members-lack-assets"
        "Die Vermögenslosigkeit der Gesellschaft und der persönlich haftenden Gesellschafter ist konkret geprüft."
        (d.assetPrerequisites p (organization asOf))]
    | _ => []
  let findings := match g.id.ground with
    | .finalRefusalWithoutAssets | .registryDeletionWithoutAssets => [grounds,
        ⟨"729-indirect-personal-liability-protects-from-special-grounds",[protectedSource],scope,
          "Der zusätzliche Auflösungsgrund scheidet wegen der konkret nachgewiesenen Beteiligung mit mittelbarer persönlicher Haftung einer natürlichen Person aus.",
          exception,if exception.established then some g.id.time else none⟩] ++ supplemental
    | _ => [grounds]
  ⟨"V729-" ++ name,description,findings,some asOf,[],[
    "Der anwendbare BGB-Stand und die Rechtsfähigkeit bei den bezeichneten Ereignissen sind Fallbelege. Die Bewertung betrifft den jeweiligen Auflösungsgrund und die angegebene Zeit."]⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem limited_duration_ends_at_the_actual_agreed_date :
    ((GroundEvidence.expiration duration).evaluate (organization 310)).time = some 310 ∧
    ((GroundEvidence.expiration duration).evaluate (organization 309)).time = none ∧
    ({duration with currentlyApplicableAgreedTermEndsWithThisEvent := .unknown}.effective (organization 900)).established false = false := by decide +kernel

theorem proceedings_must_be_opened_for_the_same_company :
    (opening.effective (organization 900)).established = true ∧
    ({opening with debtor := ⟨"Andere Schuldnerin", "Vertrag D2"⟩}.effective (organization 900)).established false = true ∧
    ({opening with actualEffectiveOpeningOfThisCompanyProceeding := .no}.effective (organization 900)).established false = true := by decide +kernel

theorem own_membership_notice_and_company_termination_are_distinct :
    (termination.effective (organization 900)).established = true ∧
    ({termination with target := .membership}.effective (organization 900)).established false = true ∧
    ({termination with target := .unknown}.effective (organization 900)).established false = false := by decide +kernel

theorem conceived_and_adopted_dissolution_resolutions_differ :
    ((GroundEvidence.resolution vote).evaluate (organization 900)).time = some 290 ∧
    ({vote with adoptedResolutionSpecificallyDissolvesThisCompany := .no}.effective (organization 900)).established false = true := by decide +kernel

theorem purpose_alternatives_preserve_factual_conflicts :
    (purpose.check (organization 900) true).established = true ∧
    ({purpose with achieved := .no,impossible := .yes}.check (organization 900) false).established = true ∧
    ({purpose with achieved := .no,impossible := .no}.check (organization 900) false).established false = true ∧
    ({purpose with impossible := .yes}.check (organization 900) true).premises.any (fun p => p.evidence == Evidence.disputed) = true := by decide +kernel

theorem asset_refusal_depends_on_actual_finality_and_personal_roles :
    ((GroundEvidence.finalRefusal insufficient (corporations 235)).evaluate (organization 900)).time = some 235 ∧
    (insufficient.dissolves (corporations 235) (organization 220)).established false = true ∧
    (insufficient.dissolves (withDirectNatural 235) (organization 900)).established false = true ∧
    ({insufficient with finality := point "Früher behauptete Rechtskraft" 190}.finalRefusal (organization 900)).premises.any (fun p => p.evidence == Evidence.disputed) = true := by decide +kernel

theorem intermediate_partner_exception_checks_precisely_its_own_roster :
    (insufficient.dissolves (withIntermediate 235) (organization 900)).established false = true ∧
    ((GroundEvidence.finalRefusal insufficient (withIntermediate 235)).exception (organization 900)).established = true ∧
    (insufficient.dissolves (withIntermediate 235 .no) (organization 900)).established = true ∧
    (insufficient.dissolves (withIntermediate 235 .unknown) (organization 900)).established false = false ∧
    (insufficient.dissolves {withIntermediate 235 with partnerRosters := (withIntermediate 234).partnerRosters} (organization 900)).established = false := by decide +kernel

theorem unbound_parties_cannot_establish_absence_of_protecting_personal_liability :
    let unnamed := insufficient.dissolves (unboundNatural (corporations 235)) (organization 900)
    let alien := insufficient.dissolves (alienCompanyLink (corporations 235)) (organization 900)
    unnamed.established = false ∧ unnamed.established false = false ∧
    alien.established = false ∧ alien.established false = false ∧
    (insufficient.dissolves (unboundNatural (withDirectNatural 235)) (organization 900)).established false = true := by decide +kernel

theorem judicial_act_and_its_underlying_conditions_are_separate :
    let differentlyDocumented := {insufficient with noAdvanceOrStundungLegallyPreventedRefusal := .unknown,
                                                     expectedAssetsWouldNotCoverProceduralCosts := .unknown}
    let unknownAssets := {erased with assets := .unknown}
    (differentlyDocumented.dissolves (corporations 235) (organization 900)).established = true ∧
    (differentlyDocumented.refusalPrerequisites (organization 900)).established = false ∧
    (unknownAssets.dissolves (corporations 250) (organization 900)).established = true ∧
    (unknownAssets.assetPrerequisites (corporations 250) (organization 900)).established = false := by decide +kernel

theorem actual_deletion_requires_the_matching_register_and_has_a_separate_assets_review :
    ((GroundEvidence.deletion erased (corporations 250)).evaluate (organization 900)).time = some 250 ∧
    ({erased with effectiveDeletionForLackOfAssets := .no}.dissolves (corporations 250) (organization 900)).established false = true ∧
    (erased.assetPrerequisites (corporations 250) (organization 900)).established = true ∧
    ({erased with assets := .found ⟨(organization 900).formation.ref,250,.yes,[⟨"Andere GmbH",.yes⟩]⟩}.assetPrerequisites (corporations 250) (organization 900)).established = false ∧
    (erased.dissolves (withIntermediate 250) (organization 900)).established false = true := by decide +kernel

theorem additional_contract_ground_requires_the_actual_binding_clause_and_matched_event :
    ((GroundEvidence.additional furtherCause).evaluate (organization 900)).time = some 320 ∧
    ({furtherCause with legallyAgreedDissolutionForThisEvent := .no}.effective (organization 900)).established false = true ∧
    ({furtherCause with exactEventEstablishesTheAgreedCircumstance := .unknown}.effective (organization 900)).established = false := by decide +kernel

def package : Package := ⟨"partnership-dissolution-grounds","Auflösungsgründe der rechtsfähigen GbR",[
  case "befristung-abgelaufen" "Der fest vereinbarte Zeitraum ist abgelaufen." (.expiration duration) 310,
  case "befristung-laeuft" "Der bestätigte Vertragszeitraum läuft beim Bewertungszeitpunkt noch." (.expiration duration) 309,
  case "gesellschaftsinsolvenz" "Das Gericht hat die Insolvenz genau dieser Gesellschaft wirksam eröffnet." (.opening opening),
  case "fremde-insolvenz" "Der Eröffnungsbeschluss betrifft allein den anderen Rechtsträger." (.opening {opening with debtor := ⟨"Andere Schuldnerin","Vertrag D2"⟩}),
  case "nur-eroeffnungsantrag" "Ein Antrag liegt vor. Die Eröffnung dieses Verfahrens ist ausdrücklich nicht erfolgt." (.opening {opening with actualEffectiveOpeningOfThisCompanyProceeding := .no}),
  case "gesellschaftskuendigung" "Die Kündigung ist rechtswirksam und erfasst die ganze Gesellschaft." (.termination termination),
  case "mitgliedschaftskuendigung" "Die rechtlich beurteilte Erklärung betrifft allein die Mitgliedschaft." (.termination {termination with target := .membership}),
  case "kuendigungsumfang-offen" "Die Reichweite des vorliegenden Schreibens ist noch nicht rechtlich bestimmt." (.termination {termination with target := .unknown}),
  case "aufloesungsbeschluss" "Ein wirksamer Beschluss über die Auflösung dieser Gesellschaft steht fest." (.resolution vote),
  case "beschlussentwurf" "Der Entwurf wurde nicht wirksam als Auflösungsbeschluss angenommen." (.resolution {vote with adoptedResolutionSpecificallyDissolvesThisCompany := .no}),
  case "zweck-erreicht" "Das vereinbarte Reparatur- und Übergabeziel ist erreicht." (.purposeAchieved purpose),
  case "zweck-unmoeglich" "Die Erreichung des konkret fortgeltenden Zwecks ist unmöglich geworden." (.purposeImpossible {purpose with achieved := .no,impossible := .yes}),
  case "vorlaeufiges-hindernis" "Das Hindernis ist vorübergehend. Rechtlich festgestellte Unmöglichkeit ist ausdrücklich ausgeschlossen." (.purposeImpossible {purpose with achieved := .no}),
  case "zweckbelege-widersprechen" "Für genau denselben Zweck und Zeitpunkt bezeugen zwei Akten sowohl Erreichung als auch Unmöglichkeit." (.purposeAchieved {purpose with impossible := .yes}),
  case "ablehnung-rechtskraeftig" "Das auf die Gesellschaft bezogene Verfahren ist mangels Masse rechtskräftig abgelehnt. Persönlich haften ausschließlich die beiden GmbHs." (.finalRefusal insufficient (corporations 235)),
  case "rechtskraft-belegt-vorschussakte-offen" "Der bindende Beschluss belegt den Ablehnungsgrund mangels Masse. Die zugrunde gelegte Kostendeckung und Vorschussakte sind hier nicht verfügbar." (.finalRefusal {insufficient with noAdvanceOrStundungLegallyPreventedRefusal := .unknown,expectedAssetsWouldNotCoverProceduralCosts := .unknown} (corporations 235)),
  case "ablehnung-noch-nicht-rechtskraeftig" "Die Ablehnung ist bereits ergangen. Die zeitlich später belegte Rechtskraft ist am Bewertungszeitpunkt noch nicht eingetreten." (.finalRefusal insufficient (corporations 235)) 220,
  case "rechtskraft-vor-beschluss-streitig" "Ein im selben Verfahren positiv belegter Rechtskraftzeitpunkt liegt vor Erlass des Beschlusses." (.finalRefusal {insufficient with finality := point "Zu frühe Rechtskraft" 190} (corporations 190)),
  case "unmittelbar-natuerliche-person" "Clara haftet als Mitglied der GbR persönlich. Die zusätzliche Auflösung durch Ablehnungsrechtskraft scheidet aus." (.finalRefusal insufficient (withDirectNatural 235)),
  case "mittelbar-natuerliche-person" "Die persönlich haftende Hafen OHG hat mit Clara ihrerseits ein persönlich haftendes natürliches Mitglied." (.finalRefusal insufficient (withIntermediate 235)),
  case "haftung-der-natuerlichen-person-offen" "Die konkrete persönliche Haftung der natürlichen Person in der zwischengeschalteten Gesellschaft ist offen." (.finalRefusal insufficient (withIntermediate 235 .unknown)),
  case "natuerlicher-gesellschafter-ohne-identitaet" "Eine persönlich haftende natürliche Person steht ohne Kennung im Mitgliederbestand. Ob sie den gesetzlichen Sonderauflösungsgrund ausschließt, bleibt offen." (.finalRefusal insufficient (unboundNatural (corporations 235))),
  case "fremder-vertrag-der-mittelbaren-beteiligung" "Eine als persönlich haftend benannte Gesellschaft ist über die vorgelegte Akte einer anderen Gesellschaft zugeordnet. Die tatsächliche Zwischenstruktur bleibt offen." (.finalRefusal insufficient (alienCompanyLink (corporations 235))),
  case "eindeutige-natuerliche-person-trotz-unvollstaendigem-eintrag" "Ein anderweitig unbestimmter Eintrag hindert den eigenständig belegten Ausschluss durch Clara nicht." (.finalRefusal insufficient (unboundNatural (withDirectNatural 235))),
  case "loeschung-wegen-vermoegenslosigkeit" "Die Löschung desselben Registereintrags und die Prüfung der konkreten Vermögenslosigkeit der Gesellschaft und beider persönlich haftenden Mitglieder stehen fest." (.deletion erased (corporations 250)),
  case "loeschung-vollzogen-einzelvermoegen-offen" "Die rechtlich vollzogene Löschung nach § 394 FamFG ist belegt. Der ursprüngliche Vermögensbestand ist in der vorgelegten Akte offen." (.deletion {erased with assets := .unknown} (corporations 250)),
  case "keine-loeschung" "Die angeregte Löschung ist ausdrücklich nicht rechtlich vollzogen." (.deletion {erased with effectiveDeletionForLackOfAssets := .no} (corporations 250)),
  case "loeschung-vermoegensakte-fremd" "Die Vermögensakte nennt eine andere GmbH. Die Vermögenslage der beiden hier persönlich haftenden Personen bleibt ungeklärt." (.deletion {erased with assets := .found ⟨(organization 900).formation.ref,250,.yes,[⟨"Andere GmbH",.yes⟩]⟩} (corporations 250)),
  case "vereinbarter-todesfall" "Der Gesellschaftsvertrag bestimmt den konkret festgestellten Tod dieser Gesellschafterin wirksam als weiteren Auflösungsgrund." (.additional furtherCause),
  case "todesfall-ohne-aufloesungsabrede" "Der Tod ist festgestellt. Der Gesellschaftsvertrag enthält nach geprüfter Akte keine daran anknüpfende Auflösungsabrede." (.additional {furtherCause with legallyAgreedDissolutionForThisEvent := .no})
]⟩

end GermanLegalLean.BGB.PartnershipDissolutionGroundsCases
