import GermanLegalLean.Statutes.BGB.PaymentTermsMandatory
import GermanLegalLean.Statutes.BGB.PaymentInformationCases

namespace GermanLegalLean.BGB.PaymentTermsMandatoryCases

open PaymentTermsMandatory
open PaidBusinessManagement (RuleSection)
open PaymentInformationTerritory (Context)
open PaymentInformationRoles (Requirement Inquiry)
open PaymentInformationCases (reference payment observedAt event unsettled ordinary
  cashCaseContext contextFor domesticTransaction mixed purelyExternal outsideCurrency forTopic date)
open PaymentServiceScope (Reference)

private def paired (rule : RuleSection) (absatz : Option Nat := none) (satz : Option Nat := none) : Provision :=
  ⟨rule,absatz,satz,.yes⟩
private def noOther : OtherPermission := .noOtherAfterReview .yes
private def standard : Clause := {
  scope := reference
  payment := payment
  id := "Klausel über unvorteilhaft verkürzte Rückzahlung C14"
  target := paired (.payment675 'y') (some 1)
  effect := .excludingThisNormInWholeOrPart
  agreed := event "Die Parteien vereinbaren die konkrete Abweichung" 520
  userRole := .given .yes
  validlyAgreedForThisPaymentRelationship := .yes
  comparedPositionsLegallyMatch := .yes
  comparison := .receipt (.found 8700) (.found 3300) }
private def listSpecial : List Provision :=
  [paired (.payment675 's') (some 1),paired (.payment675 't') (some 2),paired (.payment675 'x') (some 1),
   paired (.payment675 'y') (some 1),paired (.payment675 'y') (some 4),paired (.payment675 'z') none (some 3)]
private def foreignLeg : PaymentInformationTerritory.Context := contextFor {mixed with placeOfComponent := .outsideEea}
private def internalLeg : PaymentInformationTerritory.Context := contextFor mixed
private def foreignCurrencyInside : PaymentInformationTerritory.Context := contextFor outsideCurrency
private def secondNonEuro : Clause := {standard with target := paired (.payment675 't') (some 2)}
private def nonEuro : Clause := {standard with target := paired (.payment675 't') (some 1) (some 3)}
private def otherTiming : Clause := {standard with target := paired (.payment675 't') (some 1) (some 1)}
private def foreignOptional : Clause := {standard with target := paired (.payment675 'g')}
private def professional (rule : RuleSection) (absatz : Option Nat := none) (satz : Option Nat := none) : Clause :=
  {standard with target := paired rule absatz satz,userRole := .given .no}
private def noticePeriod (absatz : Nat) : Clause :=
  { (professional (.payment676 (some 'b')) (some absatz)) with
    effect := .anotherPeriod "Im Einzelfall rechtlich bestimmt vereinbarte Frist" .yes }
private def protectedByDifferentRight : OtherPermission := .permission
  ⟨reference,standard.id,"Im Kontrollfall festgestellte gesetzliche Erlaubnis dieser Abrede",.yes⟩
private def informationCase : Requirement := forTopic (.frameworkPrecontract .feesInterestAndRates) "Entgelte und Wechselkurse"
private def departure : InformationDeparture :=
  ⟨professional (.payment675 'd') (some 1),informationCase.identifier,.yes,noOther⟩
private def originalConclusion : PerformanceBreach.Occurrence :=
  ⟨"Der ältere Zahlungsdiensterahmenvertrag wurde tatsächlich abgeschlossen",(date 2017 12 20).tick?.getD 0,.yes⟩
private def previousRelationship : PaymentInformationTerritory.Context := {cashCaseContext with
  contract := {cashCaseContext.contract with concluded := originalConclusion}
  temporal := .underArticle229Section45 (.found (date 2017 12 20)) .yes .entireRelationship}
private def beforeReform : PaymentInformationTerritory.Context := {previousRelationship with
  contract := {previousRelationship.contract with asOf := (date 2018 1 12).tick?.getD 0}
  asOf := date 2018 1 12}
private def adverseOnlineTerm : Clause := {standard with
  id := "Vor 2018 vereinbarter Ausschluss externer Online-Zahlungsauslösung"
  target := paired (.payment675 'f') (some 3) (some 1)
  agreed := originalConclusion
  comparison := .lawfullyAssessed .yes}

set_option maxRecDepth 18000
set_option maxHeartbeats 63000000

theorem a_detrimental_clause_is_prohibited_only_when_its_legal_permission_is_decided :
    (standard.prohibited cashCaseContext noOther).established ∧
    (standard.permittedDespiteDisadvantage cashCaseContext protectedByDifferentRight).established ∧
    (standard.prohibited cashCaseContext protectedByDifferentRight).established false ∧
    ({standard with comparison := .receipt (.found 4) (.found 5)}.prohibited cashCaseContext noOther).established false ∧
    ({standard with comparedPositionsLegallyMatch := .no}.prohibited cashCaseContext noOther).established false ∧
    unsettled (standard.prohibited cashCaseContext .unknown) ∧
    unsettled (standard.prohibited cashCaseContext (.permission
      ⟨reference,"Anderer geprüfter Klauseltext","Nur dafür bestätigte Ausnahme",.yes⟩)) :=
  by decide +kernel

theorem third_state_outside_parts_disapply_the_list_but_only_allow_deviation_from_other_rules :
    listSpecial.all (fun p => ({standard with target := p}.territoryExcludesRule foreignLeg).established) ∧
    listSpecial.all (fun p => ({standard with target := p}.territoryExcludesRule (contextFor purelyExternal)).established) ∧
    (standard.territoryExcludesRule internalLeg).established false ∧
    (standard.territoryExcludesRule foreignCurrencyInside).established false ∧
    (foreignOptional.thirdStateAllowsDerogation foreignLeg).established ∧
    (foreignOptional.permittedDespiteDisadvantage foreignLeg noOther).established ∧
    (standard.thirdStateAllowsDerogation foreignLeg).established false ∧
    (standard.permittedDespiteDisadvantage foreignLeg noOther).established false ∧
    (foreignOptional.prohibited internalLeg noOther).established :=
  by decide +kernel

theorem non_euro_derogation_applies_to_its_exact_provisions_even_within_the_eea :
    (nonEuro.nonEuroAllowsDerogation foreignCurrencyInside).established ∧
    (secondNonEuro.nonEuroAllowsDerogation foreignCurrencyInside).established ∧
    (otherTiming.nonEuroAllowsDerogation foreignCurrencyInside).established false ∧
    (nonEuro.nonEuroAllowsDerogation cashCaseContext).established false ∧
    (nonEuro.nonEuroAllowsDerogation (contextFor {domesticTransaction with currency := .other "SEK" .yes})).established ∧
    unsettled (nonEuro.nonEuroAllowsDerogation (contextFor {domesticTransaction with currency := .unknown})) :=
  by decide +kernel

theorem an_established_non_consumer_role_can_waive_the_exact_exclusions_or_choose_a_different_period :
    ((professional (.payment675 'd') (some 1)).professionalCanExcludeNorm cashCaseContext).established ∧
    ((professional (.payment675 'd') (some 6)).professionalCanExcludeNorm cashCaseContext).established false ∧
    ((professional (.payment675 'f') (some 5) (some 2)).professionalCanExcludeNorm cashCaseContext).established ∧
    ((professional (.payment675 'f') (some 5) (some 1)).professionalCanExcludeNorm cashCaseContext).established false ∧
    ((professional (.payment675 'x') (some 1)).professionalCanExcludeNorm cashCaseContext).established ∧
    ((professional (.payment676 none)).professionalCanExcludeNorm cashCaseContext).established ∧
    ((professional (.payment676 (some 'a'))).professionalCanExcludeNorm cashCaseContext).established false ∧
    ((noticePeriod 2).professionalCanChangePeriod cashCaseContext).established ∧
    ((noticePeriod 4).professionalCanChangePeriod cashCaseContext).established ∧
    ((noticePeriod 3).professionalCanChangePeriod cashCaseContext).established false ∧
    ({noticePeriod 2 with userRole := .given .yes}.professionalCanChangePeriod cashCaseContext).established false ∧
    unsettled ({noticePeriod 2 with userRole := .given .unknown}.professionalCanChangePeriod cashCaseContext) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem the_identified_lawful_departure_displaces_only_its_information_requirement :
    (informationCase.owed ordinary).established ∧
    (informationOwedWithDeparture informationCase ordinary (.found (some departure))).established false ∧
    (informationOwedWithDeparture informationCase ordinary (.found none)).established ∧
    (informationOwedWithDeparture informationCase ordinary (.found (some {
      departure with provision.userRole := .given .yes}))).established ∧
    unsettled (informationOwedWithDeparture informationCase ordinary (.found (some {departure with requirement := "Andere Pflicht"}))) :=
  by decide +kernel

theorem prohibition_for_online_access_applies_to_legacy_contracts_only_after_the_special_cutoff :
    (adverseOnlineTerm.prohibited previousRelationship noOther).established ∧
    (adverseOnlineTerm.prohibited beforeReform noOther).established false ∧
    ({adverseOnlineTerm with target := paired (.payment675 'f') (some 2)}.prohibited previousRelationship noOther).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,reference.contract ++ " / " ++ payment,outcome,g,none⟩
private def demo (id explanation : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,explanation,findings,observedAt.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675e-NACHTEIL-VERBOT" "Eine konkret vereinbarte Erstattung liegt unter der gesetzlichen Leistung. In einem Vergleich ist eine konkrete andere Ermächtigung festgestellt." [
    finding "verbot" [mandatorySource] "Die konkrete benachteiligende Abrede ist gesetzlich verboten" (standard.prohibited cashCaseContext noOther),
    finding "ausnahme" [mandatorySource] "Eine eigenständig festgestellte gesetzliche Ermächtigung gestattet die konkrete Abrede"
      (standard.permittedDespiteDisadvantage cashCaseContext protectedByDifferentRight),
    finding "rechtliche-pruefung-offen" [mandatorySource] "Die Abrede ist bereits bei unklarer anderweitiger Ermächtigung verboten"
      (standard.prohibited cashCaseContext .unknown)],
  demo "675e-ALTVERTRAG-ONLINEZUGANG" "Ein Altvertrag schränkt einen fremden Zahlungsdienst für ein Onlinekonto ein. Der Stichtag und die genaue betroffene Vorschrift werden unterschieden." [
    finding "schutz-nach-stichtag" [mandatorySource] "Nach Stichtag ist die ausschließende Abrede zum konkreten Altvertrag gesetzlich verboten"
      (adverseOnlineTerm.prohibited previousRelationship noOther),
    finding "vor-stichtag" [mandatorySource] "Die heutige Klauselregel beurteilt denselben Altvertrag schon vor dem Stichtag als verboten"
      (adverseOnlineTerm.prohibited beforeReform noOther),
    finding "anderer-absatz" [mandatorySource] "Das Sonderübergangsrecht führt auch für § 675f Abs. 2 allgemein zur Anwendung der Neufassung"
      ({adverseOnlineTerm with target := paired (.payment675 'f') (some 2)}.prohibited previousRelationship noOther)],
  demo "675e-DRITTSTAATENABSCHNITT" "Dieselbe Zahlung hat einen Bestandteil im und außerhalb des EWR. Daneben ist eine Zahlung ohne beteiligten vertraglichen EWR-Zahlungsdienstleister beschrieben." [
    finding "ganz-aussen" [carveoutSource] "Eine konkret benannte Vorschrift der Ausschlussliste gilt für die Zahlung ohne einschlägigen Zahlungsdienstleister im EWR nicht"
      (standard.territoryExcludesRule (contextFor purelyExternal)),
    finding "aussen" [carveoutSource] "Die genau benannte Erstattungsregel ist für den außerhalb des EWR getätigten Bestandteil ausgeschlossen"
      (standard.territoryExcludesRule foreignLeg),
    finding "innen" [carveoutSource] "Die Erstattungsregel entfällt auch für den konkret abgegrenzten inneren Bestandteil"
      (standard.territoryExcludesRule internalLeg),
    finding "uebrige-erlaubnis" [thirdStateSource] "Übrige Zahlungsdienstvorschrift darf durch die konkrete Abrede im äußeren Bestandteil geändert werden"
      (foreignOptional.permittedDespiteDisadvantage foreignLeg noOther)],
  demo "675e-NICHTEURO-UND-WERTSTELLUNG" "Bei Zahlung in Dollar oder schwedischen Kronen ist die Vereinbarung zu einer ausdrücklich genannten Wertstellungsregel zugrunde gelegt." [
    finding "fremdwaehrung" [nonEuroSource] "Die bezeichnete Abweichung von § 675t Abs. 1 Satz 3 ist für den Nicht-Euro-Vorgang zulässig"
      (nonEuro.nonEuroAllowsDerogation foreignCurrencyInside),
    finding "euro" [nonEuroSource] "Die Abweichung ist für dieselbe Klausel beim Euro-Vorgang zulässig"
      (nonEuro.nonEuroAllowsDerogation cashCaseContext),
    finding "fremde-regel" [nonEuroSource] "Die Erlaubnis erfasst auch § 675t Abs. 1 Satz 1"
      (otherTiming.nonEuroAllowsDerogation foreignCurrencyInside)],
  demo "675e-UNTERNEHMER-BESTIMMTE-NORM" "Für den Zahlungsdienstnutzer ist belegt, dass er kein Verbraucher ist. Die vereinbarte Nichtanwendung betrifft im Vergleich eine nicht aufgeführte Vorschrift." [
    finding "auskunft" [professionalSource] "Die konkret bezeichnete allgemeine Informationspflicht darf abbedungen werden"
      ((professional (.payment675 'd') (some 1)).professionalCanExcludeNorm cashCaseContext),
    finding "nicht-genannt" [professionalSource] "Die Befugnis umfasst auch die bezeichnete Vorschrift des § 676a"
      ((professional (.payment676 (some 'a'))).professionalCanExcludeNorm cashCaseContext),
    finding "folge-für-dieselbe-pflicht" [professionalSource] "Die gesetzliche Informationspflicht ist nach der für sie wirksam vereinbarten Nichtanwendung weiterhin geschuldet"
      (informationOwedWithDeparture informationCase ordinary (.found (some departure)))],
  demo "675e-UNTERNEHMER-ANDERE-FRIST" "Ein Nichtverbraucher vereinbart eine andere rechtlich konkret bestimmte Frist. Geprüft werden die in § 676b bezeichneten Tatbestände." [
    finding "absatz-zwei" [periodsSource] "Eine andere Frist zu § 676b Abs. 2 darf vereinbart werden"
      ((noticePeriod 2).professionalCanChangePeriod cashCaseContext),
    finding "absatz-vier" [periodsSource] "Eine andere Frist zu § 676b Abs. 4 darf vereinbart werden"
      ((noticePeriod 4).professionalCanChangePeriod cashCaseContext),
    finding "verbraucher" [periodsSource] "Die bezeichnete Abweichung ist auch gegenüber einem Verbraucher zulässig"
      ({noticePeriod 2 with userRole := .given .yes}.professionalCanChangePeriod cashCaseContext)]]

def package : Package := ⟨"mandatory-payment-service-terms","Einseitig zwingendes Zahlungsdiensterecht nach § 675e BGB",cases⟩

end GermanLegalLean.BGB.PaymentTermsMandatoryCases
