import GermanLegalLean.Statutes.BGB.Rules
import GermanLegalLean.Examples.Authority

namespace GermanLegalLean.Examples

open BGB

def healthyAt (age : Nat) : PersonFacts := {
  completedAge := some age
  pathologicalDisorder := .no
  freeChoiceExcluded := .no
  transientByNature := .no
  unconscious := .no
  temporaryDisturbance := .no }

def experiencedIncapacity : PersonFacts := {
  healthyAt 18 with
  pathologicalDisorder := .yes
  freeChoiceExcluded := .yes }

def minorBase (id description : String) (asOf : Tick := 10)
    (kind : TransactionKind := .contract) : LegalCase := {
  situation := { id, description, kind, asOf, temporalApplicability := .yes }
  person := healthyAt 17
  declarationMade := .yes
  otherwiseConcluded := .yes
  advantage := { solelyLegalAdvantage := .no }
  consent := .none
  contract := { ContractHistory.closed with
    knewMinority := .no
    consentClaimed := .no
    knewMissingConsent := .no }
  unilateralProof := .none
  authority := .none
  daily := .none }

def message (id : String) (time : Tick) (fromRole toRole : Role) : Communication :=
  ⟨id, .known time, fromRole, toRole, .yes⟩

def approve (id : String) (time : Tick) (toRole : Role := .counterparty)
    (fromRole : Role := .representative) (mode : Retroactivity := .statutory) : ContractEvent :=
  .decision ⟨message id time fromRole toRole, .approves, mode⟩

def refuse (id : String) (time : Tick) (toRole : Role := .counterparty) : ContractEvent :=
  .decision ⟨message id time .representative toRole, .refuses, .undetermined⟩

def request (time : Tick) (endTime : Option Tick) : ApprovalRequest :=
  ⟨message "Aufforderung" time .counterparty .representative, .yes, endTime,
    if endTime.isSome then .yes else .unknown⟩

def withEvents (c : LegalCase) (events : List ContractEvent) : LegalCase :=
  { c with contract := { c.contract with events } }

def withRequest (c : LegalCase) (q : ApprovalRequest) : LegalCase :=
  { c with contract := { c.contract with request := some q } }

def withId (c : LegalCase) (id description : String) : LegalCase :=
  { c with situation := { c.situation with id, description } }

def withHorizon (c : LegalCase) (asOf : Tick) : LegalCase :=
  { c with situation := { c.situation with asOf } }

def ageCases : List LegalCase :=
  let decl := fun id desc => minorBase id desc 10 .standalone
  [
    { decl "A06" "Das vollendete Lebensalter bei Abgabe beträgt sechs Jahre." with
      person := healthyAt 6 },
    { decl "A07" "Das vollendete Lebensalter bei Abgabe beträgt sieben Jahre." with
      person := healthyAt 7 },
    decl "A17" "Das vollendete Lebensalter bei Abgabe beträgt siebzehn Jahre.",
    { decl "A18" "Achtzehn vollendete Jahre, der Tatbestand des § 104 Nr. 2 fehlt." with
      person := healthyAt 18 },
    { decl "A18D" "Volljährig, aber dauerhafter Ausschluss freier Willensbestimmung." with
      person := experiencedIncapacity },
    { decl "A18U" "Volljährigkeit belegt, § 104 Nr. 2 offen." with
      person := { completedAge := some 18, unconscious := .no, temporaryDisturbance := .no } },
    { (withHorizon (decl "V1" "Bewusstlos bei Abgabe. Spätere Erholung.") 20) with
      person := { healthyAt 18 with unconscious := .yes } },
    { decl "V2" "Bei Abgabe einschlägige vorübergehende Störung und kein dauerhafter Zustand." with
      person := { healthyAt 18 with temporaryDisturbance := .yes } }
  ]

def assent : ConsentHistory := {
  ConsentHistory.none with grant := some (message "Einwilligung" 5 .representative .actor) }

def advantageCases : List LegalCase :=
  let c := minorBase "B2" "Rechtlicher Vorteil verneint. Erforderliche Einwilligung ausdrücklich ausgeschlossen."
  let revocable := { assent with revocation := some (message "Einwilligungswiderruf" 8
    .representative .counterparty), irrevocableFromRelationship := .no }
  [
    { withId c "B1" "Lediglich rechtlicher Vorteil ausdrücklich belegt." with
      advantage := { solelyLegalAdvantage := .yes } },
    c,
    { withId c "B?" "Lediglich rechtlicher Vorteil blieb ungeklärt." with advantage := {} },
    { withId c "E1" "Bei Abgabe wirksame Einwilligung des gesetzlichen Vertreters." with
      consent := assent },
    withId c "E0" "Einwilligung fehlt ausdrücklich; die Erklärungsakte ist vollständig.",
    { withId c "E?" "Die Akte lässt das Vorliegen einer vorherigen Einwilligung offen." with
      consent := { ConsentHistory.none with grantClosed := .unknown } },
    { withId c "ER" "Einwilligung wurde vor Vornahme wirksam widerrufen." with consent := revocable },
    { withId c "EB" "Das Grundverhältnis schließt einen Widerruf der Einwilligung aus." with
      consent := { revocable with irrevocableFromRelationship := .yes } },
    { withHorizon (withId c "EL" "Widerruf der Einwilligung erst nach Vornahme.") 15 with
      consent := { revocable with revocation := some (message "Einwilligungswiderruf" 12
        .representative .counterparty) } }
  ]

def decisionCases : List LegalCase :=
  let c := minorBase "G0" "Keine nachträgliche Genehmigung oder Verweigerung." 20
  let baseWithRequest := withRequest c (request 12 (some 20))
  let earlyApprove := withEvents (withRequest c (request 15 (some 24)))
    [approve "Genehmigung E1" 12 .actor]
  let earlyRefuse := withEvents (withRequest c (request 15 (some 24)))
    [refuse "Verweigerung E1" 12 .actor]
  let matured := { c with contract := { c.contract with capacityChange := some ⟨12, .yes⟩ } }
  let disposition := fun id mode => Disposition.mk id (.known 12) .yes .yes mode
  let protectedDispositions := [
    disposition "V1" .byApprover, disposition "V2" .enforcement,
    disposition "V3" .arrest, disposition "V4" .byInsolvencyAdministrator]
  let approved := withEvents c [approve "Genehmigung" 15]
  [
    c,
    withId approved "G+" "Wirksame spätere Genehmigung mit gesetzlicher Rückwirkung.",
    withId (withEvents c [approve "Genehmigung" 15 .counterparty .representative .undetermined])
      "G?" "Genehmigung wirksam. Abweichende Bestimmungen zur Rückwirkung sind ungeklärt.",
    withId (withEvents c [refuse "Verweigerung" 15]) "G-" "Wirksame ausdrückliche Verweigerung.",
    withId (withEvents c [approve "Genehmigung" 15 .counterparty .representative .prospective])
      "GS" "Wirksame Genehmigung mit gesondert zugrunde gelegter Wirkung erst ab Genehmigung.",
    { withId approved "GX" "Zwischenverfügungen in allen vier geschützten Modi." with
      contract := { approved.contract with dispositions := protectedDispositions } },
    withHorizon (withId earlyApprove "F+B" "Genehmigung an Minderjährigen vor der Aufforderung.") 13,
    withId earlyApprove "F+" "Aufforderung entkräftet frühere Genehmigung an den Minderjährigen.",
    withHorizon (withId earlyRefuse "F-B" "Wirksame Verweigerung an Minderjährigen vor Aufforderung.") 13,
    withId earlyRefuse "F-" "Aufforderung entkräftet frühere Verweigerung an Minderjährigen.",
    withId (withEvents (withRequest c (request 15 (some 24)))
      [approve "Genehmigung" 12]) "FC"
      "Frühere Genehmigung an die Gegenseite wird durch die Empfängerregel nicht entkräftet.",
    withId (withHorizon (withEvents baseWithRequest [approve "Genehmigung" 15 .actor]) 18)
      "FA0" "Genehmigung nach Aufforderung nur gegenüber dem Minderjährigen.",
    withId (withHorizon (withEvents baseWithRequest [approve "Genehmigung" 15]) 18)
      "FA1" "Rechtzeitige Genehmigung gegenüber dem anderen Teil.",
    withId baseWithRequest "FF" "Frist ist abgelaufen. Eine wirksame Genehmigung blieb aus.",
    { withId baseWithRequest "FF?" "Frist abgelaufen. Ob eine Genehmigung einging, ist offen." with
      contract := { baseWithRequest.contract with eventsClosed := .unknown } },
    withId (withEvents baseWithRequest [approve "Genehmigung" 19])
      "FG" "Vor dem rechtlich vorgegebenen Fristende genehmigt.",
    withHorizon (withId (withEvents baseWithRequest [approve "Genehmigung" 21]) "FT"
      "Erklärung ging erst nach Fristablauf zu.") 22,
    withId (withRequest c (request 12 none)) "FU" "Aufforderung empfangen, Fristende offen.",
    withId matured "W0" "Übergang zur unbeschränkten Geschäftsfähigkeit ohne Genehmigung.",
    withId (withEvents matured [approve "Eigene Genehmigung" 15 .counterparty .actor])
      "W1" "Nach dem Übergang erklärt die nun unbeschränkt geschäftsfähige Person die Genehmigung.",
    withId (withEvents matured [approve "Vertretererklärung" 15])
      "W2" "Nach dem Übergang erklärt nur der frühere gesetzliche Vertreter die Genehmigung."
  ]

def withdrawalCases : List LegalCase :=
  let c := minorBase "RA" "Vor Genehmigung. Der andere Teil kannte die Minderjährigkeit nicht." 20
  let withKnowledge := fun id desc claim lack =>
    { withId c id desc with contract := { c.contract with
        knewMinority := .yes
        consentClaimed := claim
        knewMissingConsent := lack } }
  let withdrawal := fun time recipient =>
    ContractEvent.withdrawal (message "Widerruf" time .counterparty recipient)
  [
    c,
    withId (withEvents c [withdrawal 12 .representative]) "R0" "Widerruf gegenüber Vertreter.",
    withId (withEvents c [withdrawal 12 .actor]) "R1" "Widerruf direkt gegenüber Minderjährigem.",
    withKnowledge "RK" "Minderjährigkeit bekannt. Einwilligung wurde nicht behauptet." .no .no,
    withKnowledge "RB" "Fehlende Einwilligung unwahr behauptet und ihr Fehlen unbekannt." .yes .no,
    withKnowledge "RF" "Der andere Teil kannte die Minderjährigkeit und das Fehlen der Einwilligung." .yes .yes,
    withKnowledge "R?" "Kenntnis der Minderjährigkeit, aber Kenntnis vom Einwilligungsmangel offen."
      .yes .unknown,
    withId (withEvents c [approve "Genehmigung" 12, withdrawal 15 .actor])
      "RG" "Widerrufsversuch nach wirksamer Genehmigung.",
    withId (withEvents c [withdrawal 12 .actor, approve "Genehmigung" 15])
      "RV" "Genehmigungsversuch nach wirksamem Widerruf."
  ]

def lawfulMeans : Means := {
  intendedForThisPurpose := .yes
  atFreeDisposal := .no
  fromRepresentative := .yes
  fromThirdPerson := .no }

def fundsCase (id description : String) (fulfilled : Evidence) (funds : Means) : LegalCase :=
  let c := minorBase id description 20
  withEvents c [.performance ⟨"Leistung P", 15, fulfilled⟩ funds]

def paid : LegalCase :=
  let c := fundsCase "LZ" "Minderjähriger erbringt die ganze Leistung mit zweckgemäß überlassenen Mitteln. Die Gegenleistung ist noch ausstehend."
    .yes lawfulMeans
  { c with contract := { c.contract with otherPartyFulfilled := .no } }

def fundsCases : List LegalCase :=
  let third := { lawfulMeans with fromRepresentative := .no, fromThirdPerson := .yes }
  [
    withHorizon (withId paid "LZ0" "Derselbe Vertrag vor dem vollständigen Bewirken.") 14,
    paid,
    fundsCase "LF" "Vollständige Leistung aus Mitteln zur freien Verfügung." .yes
      { lawfulMeans with intendedForThisPurpose := .no, atFreeDisposal := .yes },
    fundsCase "LR" "Erste von mehreren Raten gezahlt. Die vertragsmäßige Gesamtleistung ist noch nicht bewirkt."
      .no lawfulMeans,
    fundsCase "LD+" "Drittmittel mit nachgewiesener Zustimmung des Vertreters zur Überlassung."
      .yes { third with representativeAgreedToThirdPartyTransfer := .yes },
    fundsCase "LD-" "Drittmittel ohne Zustimmung des Vertreters zur Überlassung."
      .yes { third with representativeAgreedToThirdPartyTransfer := .no },
    fundsCase "LD?" "Zustimmung zur Drittüberlassung ist nicht festgestellt." .yes third,
    fundsCase "LU" "Zweckwidrig eingesetzte Mittel, Freigabe zur freien Verfügung fehlt."
      .yes { lawfulMeans with intendedForThisPurpose := .no }
  ]

def unilateralCases : List LegalCase :=
  let c := minorBase "U0" "Einseitiges Geschäft ohne erforderliche Einwilligung." 20 .unilateral
  let allowed := { c with consent := assent }
  let noWriting := { RejectionFacts.none with writtenShown := .no }
  let rejected := { noWriting with
    rejection := some (message "Zurückweisung" 15 .counterparty .actor),
    withoutCulpableDelay := .yes, becauseOfMissingProof := .yes }
  let earlyNotice := { rejected with notice := some (message "Kenntnissetzung" 8
    .representative .counterparty) }
  let lateNotice := { rejected with notice := some (message "Kenntnissetzung" 12
    .representative .counterparty) }
  let cross := { allowed with
    unilateralProof := RejectionFacts.none
    thirdPartyConsent := some { ConsentHistory.none with
      issuerRole := .other
      grant := some (message "Einwilligung des Dritten" 6 .other .actor)
      dependentUnilateral := .yes
      proofReview := { rejected with notificationRole := .other } } }
  [
    c,
    { withId allowed "U1" "Schriftliche Vorlage fehlt, es erfolgt keine Zurückweisung." with
      unilateralProof := noWriting },
    { withId allowed "U2" "Unverzüglich und gerade wegen fehlender schriftlicher Vorlage zurückgewiesen." with
      unilateralProof := rejected },
    { withId allowed "U3" "Vor Vornahme hatte der Vertreter den anderen Teil in Kenntnis gesetzt." with
      unilateralProof := earlyNotice },
    { withId allowed "U3Z" "Kenntnissetzung nach Vornahme und vor der Zurückweisung." with
      unilateralProof := lateNotice },
    { withId allowed "U4" "Zurückweisung ist ausdrücklich verspätet." with
      unilateralProof := { rejected with withoutCulpableDelay := .no } },
    { withId allowed "U?" "Ob die Zurückweisung unverzüglich erfolgte, bleibt offen." with
      unilateralProof := { rejected with withoutCulpableDelay := .unknown } },
    withId cross "U182" "Vom ausgewählten Drittkonsens abhängiges einseitiges Geschäft. Einschlägige Zurückweisung nach Vornahme.",
    { withId cross "U182V" "Bei der Einwilligung beanstandet, aber vor Vornahme des ausgewählten Geschäfts." with
      thirdPartyConsent := cross.thirdPartyConsent.map fun history =>
        { history with proofReview := { history.proofReview with
          rejection := some (message "Beanstandung" 8 .counterparty .actor) } } }
  ]

def dailyBase : LegalCase :=
  { minorBase "T1" "Volljähriger Geschäftsunfähiger hat im Alltagsgeschäft mit geringwertigen Mitteln erfüllt. Beide Leistungen sind bewirkt." 20 with
    person := experiencedIncapacity
    daily := {
      dailyTransaction := .yes, lowValueMeans := .yes,
      performance := some ⟨"Leistung P", 12, .yes⟩, performanceClosed := .yes,
      counterperformanceAgreed := .yes, counterperformance := some ⟨"Leistung G", 15, .yes⟩,
      counterperformanceClosed := .yes, dangerPerson := .no, dangerAssets := .no } }

def dailyCases : List LegalCase :=
  let c := dailyBase
  [
    withHorizon (withId c "T0" "Derselbe Vertrag vor dem Bewirken der Leistungen.") 10,
    c,
    { withId c "TP" "Das Alltagsgeschäft birgt eine erhebliche Gefahr für die Person." with
      daily := { c.daily with dangerPerson := .yes } },
    { withId c "TV" "Das Alltagsgeschäft birgt eine erhebliche Gefahr für das Vermögen." with
      daily := { c.daily with dangerAssets := .yes } },
    { withId c "TD?" "Erhebliche Gefahr für die Person ist nicht festgestellt." with
      daily := { c.daily with dangerPerson := .unknown } },
    { withId c "TL" "Obwohl vereinbart, blieb die Gegenleistung ausdrücklich aus." with
      daily := { c.daily with counterperformance := none } },
    { withId c "TM" "Bei gleichen Leistungsumständen beträgt das vollendete Lebensalter sechs." with
      person := healthyAt 6 },
    { withId c "TG" "Die Erfüllung mit geringwertigen Mitteln ist ausgeschlossen." with
      daily := { c.daily with lowValueMeans := .no } },
    { withId c "TG?" "Erfüllbarkeit mit geringwertigen Mitteln offen." with
      daily := { c.daily with lowValueMeans := .unknown } },
    { withId c "TØ" "Eine Gegenleistung wurde ausdrücklich nicht vereinbart." with
      daily := { c.daily with counterperformanceAgreed := .no, counterperformance := none } },
    { withId c "T1052" "Volljährige Person war nur konkret bei Abgabe bewusstlos." with
      person := { healthyAt 18 with unconscious := .yes } }
  ]

def profileCase : LegalCase := {
  minorBase "P" "Künstlicher Grenzfall: ein Vorteil samt ausdrücklich bezeichneter, abtrennbarer Zusatzpflicht." with
  advantage := { solelyLegalAdvantage := .yes, hypotheticalCollateralObligation := .yes } }

def boundaryCases : List LegalCase :=
  let c := minorBase "I" "Belege für und gegen eine wirksame Einwilligung."
  [
    { c with consent := { assent with grant := assent.grant.map fun g =>
        { g with stamp := { g.stamp with occurred := .disputed } } } },
    { withId c "M" "Vertretungsbefugnis und Zugang des angeblichen Konsenses ungeklärt." with
      consent := { assent with grant := assent.grant.map fun g =>
        { g with actorAuthorized := .unknown, stamp := { g.stamp with access := .unknown } } },
      outsideQuestion := some "Vertretungsbefugnis, Zugang und Form der ausgewählten Transaktion selbst beurteilen." },
    withEvents (minorBase "Z" "Bewusst fehlerhafte chronologische Vertragsakte." 20)
      [approve "Genehmigung" 15, refuse "Verweigerung" 12],
    profileCase
  ]

def integratedAuthorityCases : List LegalCase :=
  authorityExamples.map fun (s, facts) =>
    { minorBase s.id s.description s.asOf s.kind with situation := s, authority := facts }

def allCases : List LegalCase :=
  ageCases ++ advantageCases ++ decisionCases ++ withdrawalCases ++ fundsCases ++
    unilateralCases ++ integratedAuthorityCases ++ dailyCases ++ boundaryCases

end GermanLegalLean.Examples
