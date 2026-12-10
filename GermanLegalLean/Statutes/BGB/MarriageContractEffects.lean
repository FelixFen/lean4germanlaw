import GermanLegalLean.Statutes.BGB.MarriageContractCare
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.MarriageContractEffects

open FamilySupport MarriageContracts MarriageContractCare
open AvoidanceGrounds (Moment)
open KinshipAndParentage (Event)

abbrev transactionSource := "bgb.1412.1.1.defense-against-transaction-only-with-knowledge-or-gross-negligence"
abbrev judgmentSource := "bgb.1412.1.2.defense-against-judgment-only-with-knowledge-or-gross-negligence"
abbrev restrictionSource := "bgb.1413.1.revocation-restriction-only-by-marriage-contract"
abbrev importantSource := "bgb.1413.1.revocation-for-important-reason-remains-permitted"
abbrev statutorySeparationSource := "bgb.1414.1.separation-if-statutory-regime-excluded-or-ended"
abbrev extendedSeparationSource := "bgb.1414.2.separation-if-equalization-excluded-or-community-ended"
abbrev communitySource := "bgb.1415.1.community-rules-apply-when-chosen-by-marriage-contract"

inductive LawReview where
  | noRestrictiveReferrals (completed : Evidence)
  | individualReferral (referral : Referral) (allOtherReferralsReviewed : Evidence)
  | unknown | disputed
  deriving Repr

def LawReview.allowed (choice : LawReview) (c : Contract) (source : String) : Guard :=
  match choice with
  | .noRestrictiveReferrals complete =>
    fact source "Eine für diesen Ehevertrag nach § 1409 verbotene Verweisung ist durch Prüfung ausgeschlossen" complete
  | .individualReferral r other =>
    if r.contract != c.id || r.clause.isEmpty || r.referencedCode.isEmpty then
      gap source "Die beurteilte Verweisung und ihre Zielnorm betreffen genau diesen Ehevertrag"
    else .all [fact source "Andere möglicherweise unzulässige Bezugnahmen sind geprüft und ausgeschlossen" other,
      .deny (r.restricts c source (fun law => match law with | .stillCurrentDomestic => false | _ => true))]
  | .unknown => gap source "Die Reichweite der Bezugnahmen nach § 1409 ist geprüft"
  | .disputed => fact source "Die Zulässigkeit dieser ehevertraglichen Bezugnahme ist streitig" .disputed

structure OperativeAgreement where
  contract : Contract
  terms : Terms
  form : FormRoute
  first : SpouseParticipation
  second : SpouseParticipation
  law : LawReview
  begins : Event
  declarationsMatchTheProvenForm : Evidence := .unknown
  remainingValidityConditionsSatisfied : Evidence := .unknown
  earlierRegimeFitsTheIdentifiedChange : Evidence := .unknown
  deriving Repr

def OperativeAgreement.applies (a : OperativeAgreement) (atTime : Tick) (source : String) : Guard :=
  let c := a.contract
  .all [c.marriageInEffect source atTime,a.terms.bound c source,a.form.satisfied c,a.law.allowed c source,
    .check "Die beurteilten Erklärungen sind genau den beiden Vertragsseiten zugeordnet"
      (a.first.spouse == c.marriage.first && a.second.spouse == c.marriage.second),
    (match a.form with
    | .jointNotarial r => .check "Die Personen in der geprüften Niederschrift sind gerade die hier geprüften Erklärenden"
        (r.first.actor == a.first.formActor && r.second.actor == a.second.formActor)
    | _ => .top),
    fact source "Beide Erklärungen sind demselben formgerecht zugeordneten Vertragsschluss zugewiesen" a.declarationsMatchTheProvenForm,
    a.first.accepts c a.terms atTime,a.second.accepts c a.terms atTime,
    a.begins.byCutoff source "Vertragswirkungen sind im angegebenen Umfang bis zum Prüfzeitpunkt eingetreten" atTime,
    (match c.signed.time,a.begins.time with
    | some signed,some begins => .all [
      .check "Die beurteilte Wirksamkeit setzt frühestens zum Vertragsschluss ein" (signed ≤ begins),
      c.marriageInEffect source begins]
    | _,_ => gap source "Vertragsschluss und Beginn seiner güterrechtlichen Wirkung sind zeitlich zugeordnet"),
    fact source "Die übrigen Wirksamkeitsvoraussetzungen für den zugeordneten Ehevertrag sind geprüft"
      a.remainingValidityConditionsSatisfied]

inductive ProtectedSituation where
  | transaction (id : String) (undertaken : Event) (betweenSpouseAndThird : Evidence)
  | judgment (id docket : String) (pending decided final : Event) (betweenSpouseAndThird : Evidence)
  deriving Repr

def ProtectedSituation.start : ProtectedSituation → Event
  | .transaction _ undertaken _ => undertaken
  | .judgment _ _ pending _ _ _ => pending

def ProtectedSituation.availableSince : ProtectedSituation → Event
  | .transaction _ undertaken _ => undertaken
  | .judgment _ _ _ _ final _ => final

def ProtectedSituation.id : ProtectedSituation → String
  | .transaction id .. | .judgment id .. => id

def ProtectedSituation.source : ProtectedSituation → String
  | .transaction .. => transactionSource
  | .judgment .. => judgmentSource

def ProtectedSituation.bound (s : ProtectedSituation) (asOf : Tick) : Guard :=
  let source := s.source
  match s with
  | .transaction id action participants => .all [
    .check "Das konkret beurteilte Rechtsgeschäft ist bezeichnet" !id.isEmpty,
    action.byCutoff source "Vornahme des bezeichneten Rechtsgeschäfts ist festgestellt" asOf,
    fact source "Das Rechtsgeschäft wurde zwischen diesem Ehegatten und diesem Dritten vorgenommen" participants]
  | .judgment id docket pending decided final participants => .all [
    .check "Urteil und Rechtsstreit sind identifiziert" (!id.isEmpty && !docket.isEmpty),
    pending.byCutoff source "Die Rechtshängigkeit des konkret bezeichneten Rechtsstreits ist festgestellt" asOf,
    decided.byCutoff source "Das bezeichnete Urteil aus diesem Rechtsstreit wurde erlassen" asOf,
    final.byCutoff source "Das bezeichnete Urteil ist rechtskräftig" asOf,
    (match pending.time,decided.time,final.time with
    | some start,some decision,some ended => .check "Rechtshängigkeit, Urteil und Rechtskraft folgen in dieser Reihenfolge"
        (start ≤ decision && decision ≤ ended)
    | _,_,_ => gap source "Verfahrensbeginn, Urteil und Rechtskraft sind zeitlich zugeordnet"),
    fact source "Das rechtskräftige Urteil ist zwischen genau diesem Ehegatten und dem Dritten ergangen" participants]

structure KnowledgeAtEvent where
  contract : String
  situation : String
  third : String
  atTime : Tick
  knewExistenceOfAgreement : Evidence := .unknown
  grosslyNegligentlyUnawareOfExistence : Evidence := .unknown
  deriving Repr

structure ThirdPartyDefense where
  contract : String
  spouse : String
  third : String
  argument : String
  basedOnThisGenuineChangeOfMaritalRegime : Evidence := .unknown
  target : ProtectedSituation
  knowledge : KnowledgeAtEvent
  deriving Repr

def ThirdPartyDefense.awareness (d : ThirdPartyDefense) : Guard :=
  let k := d.knowledge
  let source := d.target.source
  if k.contract != d.contract || k.situation != d.target.id || k.third != d.third then
    gap source "Kenntnisbefund betrifft den Dritten, das Vorhandensein dieses Ehevertrags und den maßgeblichen Vorgang"
  else if d.target.start.time != some k.atTime then
    gap source "Kenntnis oder Unkenntnis beim gesetzlich maßgeblichen Zeitpunkt ist gesondert festgestellt"
  else
    if k.knewExistenceOfAgreement == .yes && k.grosslyNegligentlyUnawareOfExistence == .yes then
      fact source "Kenntnis und zugleich grob fahrlässige Unkenntnis desselben Vertrags sind widersprüchlich belegt" .disputed
    else .any [
      fact source "Der Dritte kannte das Vorhandensein des konkret bezeichneten Ehevertrags" k.knewExistenceOfAgreement,
      fact source "Der Dritte blieb über das Vorhandensein des Ehevertrags infolge grober Fahrlässigkeit in Unkenntnis"
        k.grosslyNegligentlyUnawareOfExistence]

def ThirdPartyDefense.bound (d : ThirdPartyDefense) (a : OperativeAgreement) : Guard :=
  let c := a.contract
  let source := d.target.source
  .all [
    .check "Ehegatte, beteiligter Dritter, Einwendung und Ausgangsvertrag sind dem gleichen Vorgang zugeordnet"
      (d.contract == c.id && c.marriage.contains d.spouse && !d.third.isEmpty &&
        !c.marriage.contains d.third && !d.argument.isEmpty),
    d.target.bound c.asOf,
    (match d.target.start.time with
    | some relevant => a.applies relevant source
    | none => gap source "Rechtlich maßgeblicher Zeitpunkt des Drittvorgangs und anwendbarer Ehevertrag sind verbunden"),
    fact source "Die konkrete Einwendung folgt aus dem Ausschluss oder der Änderung des gesetzlichen Güterstands oder der Aufhebung oder Änderung seiner vertraglichen Regelung"
      d.basedOnThisGenuineChangeOfMaritalRegime]

def ThirdPartyDefense.allowed (d : ThirdPartyDefense) (a : OperativeAgreement) : Guard :=
  .all [d.bound a,d.awareness]

def ThirdPartyDefense.rule (d : ThirdPartyDefense) (a : OperativeAgreement) : Branch String :=
  let id := match d.target with
    | .transaction .. => "einwendung-aus-ehevertrag-gegen-drittgeschaeft-zulaessig"
    | .judgment .. => "einwendung-aus-ehevertrag-gegen-rechtskraeftiges-urteil-zulaessig"
  emit id (d.contract ++ " / " ++ d.third ++ " / " ++ d.target.id ++ " / " ++ d.argument)
    "Die bezeichnete güterrechtliche Einwendung erfüllt für den beurteilten Vorgang die Voraussetzungen der Kenntnisroute nach § 1412."
    [d.target.source] (d.allowed a) d.target.start.time

structure LegacyRegistration where
  contract : String
  situation : String
  registerEntry : String
  recorded : Event
  relevantDate : Moment
  invoked : Moment
  earlierEntryCarriesThisDefense : Evidence := .unknown
  legallyRetainsItsEffect : Evidence := .unknown
  deriving Repr

def LegacyRegistration.supports (p : LegacyRegistration) (d : ThirdPartyDefense) (a : OperativeAgreement) : Guard :=
  let source := d.target.source
  let abolition : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2023 1 1,0⟩
  let boundary := Std.Time.PlainDate.ofYearMonthDayClip 2028 1 1
  let lastRegistryDay := Std.Time.PlainDate.ofYearMonthDayClip 2037 12 31
  .all [d.bound a,
    .check "Alte Registereintragung ist genau diesem Ehevertrag und der Einwendung gegen diesen Vorgang zugeordnet"
      (p.contract == d.contract && p.situation == d.target.id && !p.registerEntry.isEmpty),
    (match d.target.start.time,p.relevantDate.tick?,p.invoked.tick? with
    | some relevant,some transformed,some assertion => .all [
      .check "Das Kalenderdatum gehört zum maßgeblichen Rechtsgeschäft oder Eintritt der Rechtshängigkeit"
        (relevant == transformed && relevant ≤ assertion && assertion ≤ a.contract.asOf),
      d.target.availableSince.byCutoff source "Der Vorgang oder das rechtskräftige Urteil liegt bei Erhebung der Einwendung bereits vor" assertion,
      p.recorded.byCutoff source "Die einschlägige Registereintragung bestand spätestens beim konkret beurteilten Vorgang" relevant,
      match p.recorded.time,abolition.tick? with
      | some entry,some abolished => .check "Die Buchung gehört zum Altbestand des Güterrechtsregisters vor dem 1. Januar 2023" (entry < abolished)
      | _,_ => gap source "Zeitpunkt der erstmaligen Eintragung, unabhängig von späteren Abschriften, ist festgestellt"]
    | _,_,_ => gap source "Kalenderdatum und Erhebungszeitpunkt sind dem konkreten Drittvorgang zugeordnet"),
    .check "Der maßgebliche Tag fällt vor den 1. Januar 2028" (compare p.relevantDate.day boundary == .lt),
    .check "Die Einwendung wird spätestens am 31. Dezember 2037 erhoben" ((compare p.invoked.day lastRegistryDay).isLE),
    fact source "Die früher eingetragene Regelung trägt in diesem Umfang die bezeichnete Einwendung nach Art. 229 § 64 Absatz 1 EGBGB"
      p.earlierEntryCarriesThisDefense,
    fact source "Eintragsfortwirkung einschließlich etwaiger Unrichtigkeit oder Verlegung des gewöhnlichen Aufenthalts nach Art. 229 § 64 Absatz 3 EGBGB ist festgestellt"
      p.legallyRetainsItsEffect]

def LegacyRegistration.rule (p : LegacyRegistration) (d : ThirdPartyDefense) (a : OperativeAgreement) : Branch String :=
  emit "einwendung-auch-aufgrund-fortwirkender-registereintragung" (d.contract ++ " / " ++ p.registerEntry ++ " / " ++ d.target.id)
    "Eine wirksame alte Registereintragung ist innerhalb der Übergangsgrenzen eine eigenständige Grundlage dieser Einwendung."
    [d.target.source] (p.supports d a) p.invoked.tick?

structure ManagementTransfer where
  parties : Couple
  id : String
  controlledAssets : String
  owner : String
  manager : String
  entrusted : Event
  managementForThisOwnerContinues : Evidence := .unknown
  deriving Repr

def ManagementTransfer.active (m : ManagementTransfer) (source : String) : Guard := .all [
  m.parties.between m.owner m.manager source,
  .check "Überlassungsvorgang und genau das überlassene Vermögen sind konkret bezeichnet"
    (!m.id.isEmpty && !m.controlledAssets.isEmpty),
  m.entrusted.byCutoff source "Der Ehegatte hat dem anderen dieses Vermögen zur Verwaltung überlassen" m.parties.atTime,
  fact source "Die ausdrücklich zugeordnete Überlassung besteht im Prüfzeitpunkt noch" m.managementForThisOwnerContinues]

inductive ManagementRestriction where
  | noApplicable (complete : Evidence)
  | onlyInformal (rule : String) (reviewedNoOperativeContractualRestriction : Evidence)
  | byContract (agreement : OperativeAgreement) (entrusted : String) (limitsThisOwnerInThisCircumstance : Evidence)
  | unknown | disputed
  deriving Repr

def ManagementRestriction.blocks (q : ManagementRestriction) (m : ManagementTransfer) : Guard :=
  match q with
  | .noApplicable .yes => .bottom
  | .onlyInformal rule .yes =>
    if rule.isEmpty then gap restrictionSource "Die informelle Beschränkung ist identifiziert" else .bottom
  | .byContract agreement entrusted applies =>
    if agreement.contract.marriage == m.parties.marriage && entrusted == m.id then .all [
      agreement.applies m.parties.atTime restrictionSource,
      fact restrictionSource "Die bezeichnete ehevertragliche Abrede beschränkt das Widerrufsrecht im konkreten Umfang" applies]
    else gap restrictionSource "Die Abrede ist dieser Verwaltungsüberlassung und dieser Ehe zugeordnet"
  | .noApplicable .disputed | .onlyInformal _ .disputed | .disputed =>
    fact restrictionSource "Der rechtliche Bestand einer einschlägigen ehevertraglichen Widerrufsbeschränkung ist streitig" .disputed
  | _ => gap restrictionSource "Die einschlägige Vereinbarung zur Verwaltung und mögliche Beschränkungen sind geprüft"

def ManagementTransfer.rules (m : ManagementTransfer) (q : ManagementRestriction) (important : Evidence) : List (Branch String) :=
  let key := m.parties.marriage.marriage ++ " / " ++ m.id ++ " / " ++ m.controlledAssets
  [emit "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig" key
    "Soweit keine einschlägige wirksame ehevertragliche Beschränkung eingreift, kann der Ehegatte die Überlassung jederzeit widerrufen."
    [restrictionSource] (.all [m.active restrictionSource,.deny (q.blocks m)]) (some m.parties.atTime),
   emit "ehevertrag-begrenzt-widerruf-der-verwaltung-im-vereinbarten-umfang" key
    "Die konkret zugeordnete wirksame ehevertragliche Regelung kann den Widerruf im bezeichneten Umfang ausschließen oder einschränken."
    [restrictionSource] (.all [m.active restrictionSource,q.blocks m]) (some m.parties.atTime),
   emit "widerruf-der-verwaltung-aus-wichtigem-grund-zulaessig" key
    "Mit festgestelltem wichtigem Grund bleibt der Widerruf der konkreten Verwaltungsüberlassung zulässig."
    [importantSource] (.all [m.active importantSource,
      fact importantSource "Ein wichtiger Grund für den Widerruf gerade dieser Vermögensverwaltung ist rechtlich festgestellt" important])
    (some m.parties.atTime)]

inductive AlternativeAgreement where
  | noDifferent (classified : Evidence)
  | providesDifferent (regime : String) (operativeForThisChange : Evidence)
  | unknown | disputed
  deriving Repr

def AlternativeAgreement.displaces (v : AlternativeAgreement) (t : Terms) (source : String) : Guard :=
  if t.changes.contains .chooseCommunity then
    match v with
    | .noDifferent .yes | .providesDifferent _ .no | .providesDifferent _ .disputed | .noDifferent .disputed | .disputed =>
      fact source "Die konkret vereinbarte Gütergemeinschaft widerspricht dem Befund zur abweichenden Regelung" .disputed
    | _ => .top
  else match v with
    | .noDifferent .yes => .bottom
    | .providesDifferent regime operative => .all [
      .check "Die abweichende güterrechtliche Regelung ist bezeichnet" !regime.isEmpty,
      fact source "Die bezeichnete abweichende Regelung bestimmt für diesen Fall etwas anderes" operative]
    | .noDifferent .disputed | .disputed => fact source "Eine abweichende ehevertragliche Regelung ist streitig" .disputed
    | _ => gap source "Der Ehevertrag wurde für diese Änderung auf eine abweichende Regelung geprüft"

def OperativeAgreement.regimeRules (a : OperativeAgreement) (alternative : AlternativeAgreement) : List (Branch String) :=
  let c := a.contract
  let subject := c.marriage.marriage ++ " / " ++ c.id
  let relative (source : String) (test : Change → Bool) := Guard.all [
    a.applies c.asOf source,
    fact source "Der bisherige Güterstand und die konkrete Rechtswirkung der bezeichneten Vertragsänderung sind zugeordnet"
      a.earlierRegimeFitsTheIdentifiedChange,
    a.terms.identifiedChange source "Die zugeordnete güterrechtliche Änderung fällt unter den bezeichneten Tatbestand" test,
    .deny (alternative.displaces a.terms source)]
  [emit "guetertrennung-bei-ausschluss-oder-aufhebung-des-gesetzlichen-gueterstands" subject
    "Bei Ausschluss oder Aufhebung des gesetzlichen Güterstands tritt unter der geprüften Vertragsauslegung Gütertrennung ein."
    [statutorySeparationSource] (relative statutorySeparationSource
      (fun k => k == .excludeStatutory || k == .endStatutory)) a.begins.time,
   emit "guetertrennung-bei-ausschluss-der-ausgleichsforderung-oder-aufhebung-der-guetergemeinschaft" subject
    "Der Ausschluss des Zugewinnausgleichs oder die Aufhebung der Gütergemeinschaft führt bei der geprüften Vertragslage zu Gütertrennung."
    [extendedSeparationSource] (relative extendedSeparationSource
      (fun k => k == .excludeGainEqualization || k == .endCommunity)) a.begins.time,
   emit "vereinbarte-guetergemeinschaft-nach-den-nachfolgenden-vorschriften" subject
    "Mit wirksamer Vereinbarung der Gütergemeinschaft gelten die nachfolgenden gesetzlichen Bestimmungen für die bezeichnete Ehe."
    [communitySource] (.all [a.applies c.asOf communitySource,
      a.terms.identifiedChange communitySource "Die Ehegatten haben für diesen Zeitpunkt Gütergemeinschaft vereinbart" (· == .chooseCommunity)])
    a.begins.time]

end GermanLegalLean.BGB.MarriageContractEffects
