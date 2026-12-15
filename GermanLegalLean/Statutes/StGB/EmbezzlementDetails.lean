import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.EmbezzlementDetails

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-embezzlement`. -/
def abuseSource := "stgb.266.1.1.missbrauchsuntreue"
def fiduciaryBreachSource := "stgb.266.1.1.treubruchuntreue"
def disadvantageSource := "stgb.266.1.1.nachteil-des-betreuten"
def corresponding266Source := "stgb.266.2.1.corresponding-application"
def cardMisuseSource := "stgb.266b.1.1.missbrauch-scheck-kreditkarte"
def corresponding266bSource := "stgb.266b.2.1.corresponding-application-248a"

structure Facts where
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  /-- Missbrauchstatbestand: Befugnis durch Gesetz eingeräumt. -/
  authorityByLaw : Evidence := .unknown
  /-- Missbrauchstatbestand: Befugnis durch behördlichen Auftrag eingeräumt. -/
  authorityByOfficialOrder : Evidence := .unknown
  /-- Missbrauchstatbestand: Befugnis durch Rechtsgeschäft eingeräumt. -/
  authorityByLegalTransaction : Evidence := .unknown
  /-- Befugnis, über fremdes Vermögen zu verfügen. -/
  powerToDisposeOfForeignAssets : Evidence := .unknown
  /-- Befugnis, einen anderen zu verpflichten. -/
  powerToBindAnother : Evidence := .unknown
  /-- Mißbrauch der Befugnis. -/
  abusesAuthority : Evidence := .unknown
  /-- Treubruchtatbestand: Pflicht kraft Gesetzes. -/
  dutySourceByLaw : Evidence := .unknown
  /-- Treubruchtatbestand: Pflicht kraft behördlichen Auftrags. -/
  dutySourceByOfficialOrder : Evidence := .unknown
  /-- Treubruchtatbestand: Pflicht kraft Rechtsgeschäfts. -/
  dutySourceByLegalTransaction : Evidence := .unknown
  /-- Treubruchtatbestand: Pflicht kraft eines Treueverhältnisses. -/
  dutySourceByFiduciaryRelationship : Evidence := .unknown
  /-- Pflicht, fremde Vermögensinteressen wahrzunehmen. -/
  dutyToSafeguardForeignAssetInterests : Evidence := .unknown
  /-- Verletzung der Pflicht zur Wahrnehmung fremder Vermögensinteressen. -/
  breachesDuty : Evidence := .unknown
  /-- Dadurch Nachteilszufügung an den, dessen Vermögensinteressen zu betreuen sind.
      Der gepinnte Text des § 266 Abs. 1 enthält kein weiteres subjektives
      Merkmal (insbesondere keine Bereicherungs- oder Schädigungsabsicht);
      ein solches wird deshalb nicht als Tatbestandsprämisse geführt. -/
  causesDisadvantageToPrincipal : Evidence := .unknown
  /-- § 266b: Möglichkeit durch Überlassung einer Scheckkarte eingeräumt. -/
  chequeCardHandedOver : Evidence := .unknown
  /-- § 266b: Möglichkeit durch Überlassung einer Kreditkarte eingeräumt. -/
  creditCardHandedOver : Evidence := .unknown
  /-- Möglichkeit, den Aussteller zu einer Zahlung zu veranlassen. -/
  possibilityToCauseIssuerPayment : Evidence := .unknown
  /-- Mißbrauch der durch Kartenüberlassung eingeräumten Möglichkeit. -/
  abusesCardPossibility : Evidence := .unknown
  /-- Dadurch Schädigung des Ausstellers. -/
  damagesIssuer : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | abuseOfAuthorityUntreue
  | breachOfFiduciaryDutyUntreue
  | misuseOfChequeOrCreditCard
  deriving Repr

def Outcome.text : Outcome → String
  | .abuseOfAuthorityUntreue =>
      "Untreue durch Mißbrauch der Befugnis (§ 266 Abs. 1): Wer die ihm durch Gesetz, behördlichen Auftrag oder Rechtsgeschäft eingeräumte Befugnis, über fremdes Vermögen zu verfügen oder einen anderen zu verpflichten, mißbraucht und dadurch dem, dessen Vermögensinteressen er zu betreuen hat, Nachteil zufügt, wird mit Freiheitsstrafe bis zu fünf Jahren oder mit Geldstrafe bestraft."
  | .breachOfFiduciaryDutyUntreue =>
      "Untreue durch Verletzung der Vermögensbetreuungspflicht (§ 266 Abs. 1): Wer die ihm kraft Gesetzes, behördlichen Auftrags, Rechtsgeschäfts oder eines Treueverhältnisses obliegende Pflicht, fremde Vermögensinteressen wahrzunehmen, verletzt und dadurch dem, dessen Vermögensinteressen er zu betreuen hat, Nachteil zufügt, wird mit Freiheitsstrafe bis zu fünf Jahren oder mit Geldstrafe bestraft."
  | .misuseOfChequeOrCreditCard =>
      "Mißbrauch von Scheck- und Kreditkarten (§ 266b Abs. 1): Wer die ihm durch die Überlassung einer Scheckkarte oder einer Kreditkarte eingeräumte Möglichkeit, den Aussteller zu einer Zahlung zu veranlassen, mißbraucht und diesen dadurch schädigt, wird mit Freiheitsstrafe bis zu drei Jahren oder mit Geldstrafe bestraft."

def authoritySourceGuard (facts : Facts) : Guard :=
  .any [.fact "Die Befugnis ist dem Täter durch Gesetz eingeräumt" facts.authorityByLaw [abuseSource],
    .fact "Die Befugnis ist dem Täter durch behördlichen Auftrag eingeräumt" facts.authorityByOfficialOrder [abuseSource],
    .fact "Die Befugnis ist dem Täter durch Rechtsgeschäft eingeräumt" facts.authorityByLegalTransaction [abuseSource]]

def authorityContentGuard (facts : Facts) : Guard :=
  .any [.fact "Die Befugnis besteht darin, über fremdes Vermögen zu verfügen" facts.powerToDisposeOfForeignAssets [abuseSource],
    .fact "Die Befugnis besteht darin, einen anderen zu verpflichten" facts.powerToBindAnother [abuseSource]]

def dutySourceGuard (facts : Facts) : Guard :=
  .any [.fact "Die Pflicht obliegt dem Täter kraft Gesetzes" facts.dutySourceByLaw [fiduciaryBreachSource],
    .fact "Die Pflicht obliegt dem Täter kraft behördlichen Auftrags" facts.dutySourceByOfficialOrder [fiduciaryBreachSource],
    .fact "Die Pflicht obliegt dem Täter kraft Rechtsgeschäfts" facts.dutySourceByLegalTransaction [fiduciaryBreachSource],
    .fact "Die Pflicht obliegt dem Täter kraft eines Treueverhältnisses" facts.dutySourceByFiduciaryRelationship [fiduciaryBreachSource]]

def disadvantageGuard (facts : Facts) : Guard :=
  .fact "Der Täter fügt dadurch dem, dessen Vermögensinteressen er zu betreuen hat, Nachteil zu"
    facts.causesDisadvantageToPrincipal [disadvantageSource]

def abuseRule (facts : Facts) : Branch Outcome :=
  ⟨"un-missbrauchsuntreue", [abuseSource, disadvantageSource, corresponding266Source], facts.actSubject,
    .abuseOfAuthorityUntreue,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, authoritySourceGuard facts,
      authorityContentGuard facts,
      .fact "Der Täter mißbraucht die Befugnis" facts.abusesAuthority [abuseSource],
      disadvantageGuard facts], some facts.actAt⟩

def fiduciaryBreachRule (facts : Facts) : Branch Outcome :=
  ⟨"un-treubruchuntreue", [fiduciaryBreachSource, disadvantageSource, corresponding266Source], facts.actSubject,
    .breachOfFiduciaryDutyUntreue,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, dutySourceGuard facts,
      .fact "Dem Täter obliegt die Pflicht, fremde Vermögensinteressen wahrzunehmen"
        facts.dutyToSafeguardForeignAssetInterests [fiduciaryBreachSource],
      .fact "Der Täter verletzt die Pflicht" facts.breachesDuty [fiduciaryBreachSource],
      disadvantageGuard facts], some facts.actAt⟩

def cardMisuseRule (facts : Facts) : Branch Outcome :=
  ⟨"un-scheck-kreditkarten-missbrauch", [cardMisuseSource, corresponding266bSource], facts.actSubject,
    .misuseOfChequeOrCreditCard,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Dem Täter ist durch die Überlassung einer Scheckkarte eine Möglichkeit eingeräumt"
          facts.chequeCardHandedOver [cardMisuseSource],
        .fact "Dem Täter ist durch die Überlassung einer Kreditkarte eine Möglichkeit eingeräumt"
          facts.creditCardHandedOver [cardMisuseSource]],
      .fact "Die Möglichkeit besteht darin, den Aussteller zu einer Zahlung zu veranlassen"
        facts.possibilityToCauseIssuerPayment [cardMisuseSource],
      .fact "Der Täter mißbraucht die Möglichkeit" facts.abusesCardPossibility [cardMisuseSource],
      .fact "Der Täter schädigt den Aussteller dadurch" facts.damagesIssuer [cardMisuseSource]], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  abuseRule facts, fiduciaryBreachRule facts, cardMisuseRule facts ]

/-- Grundfall des Missbrauchstatbestands: Befugnis durch Rechtsgeschäft, über
    fremdes Vermögen zu verfügen; Mißbrauch und Nachteil festgestellt. -/
private def base : Facts := {
  authorityByLaw := .no
  authorityByOfficialOrder := .no
  authorityByLegalTransaction := .yes
  powerToDisposeOfForeignAssets := .yes
  powerToBindAnother := .no
  abusesAuthority := .yes
  dutySourceByLaw := .no
  dutySourceByOfficialOrder := .no
  dutySourceByLegalTransaction := .no
  dutySourceByFiduciaryRelationship := .no
  dutyToSafeguardForeignAssetInterests := .no
  breachesDuty := .no
  causesDisadvantageToPrincipal := .yes
  chequeCardHandedOver := .no
  creditCardHandedOver := .no
  possibilityToCauseIssuerPayment := .no
  abusesCardPossibility := .no
  damagesIssuer := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem abuseCases :
    (abuseRule base).supported = true ∧
    (abuseRule { base with authorityByLaw := .yes, authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, powerToBindAnother := .yes }).supported = true ∧
    (abuseRule { base with authorityByOfficialOrder := .yes, authorityByLegalTransaction := .no }).supported = true ∧
    (abuseRule { base with authorityByLegalTransaction := .no }).supported = false ∧
    (abuseRule { base with powerToDisposeOfForeignAssets := .no }).supported = false ∧
    (abuseRule { base with abusesAuthority := .no }).supported = false ∧
    (abuseRule { base with causesDisadvantageToPrincipal := .no }).supported = false ∧
    openBranch (abuseRule { base with causesDisadvantageToPrincipal := .unknown }) = true ∧
    (fiduciaryBreachRule base).supported = false ∧
    (cardMisuseRule base).supported = false := by
  decide

theorem fiduciaryBreachCases :
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByFiduciaryRelationship := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }).supported = true ∧
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByOfficialOrder := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }).supported = true ∧
    (abuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByFiduciaryRelationship := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }).supported = false ∧
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByLaw := .yes, dutyToSafeguardForeignAssetInterests := .yes }).supported = false ∧
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }).supported = false ∧
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByLegalTransaction := .unknown, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }).supported = false ∧
    openBranch (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByLegalTransaction := .unknown, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes }) = true ∧
    (fiduciaryBreachRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByFiduciaryRelationship := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes, causesDisadvantageToPrincipal := .no }).supported = false := by
  decide

theorem cardMisuseCases :
    (cardMisuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes, damagesIssuer := .yes }).supported = true ∧
    (abuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes, damagesIssuer := .yes }).supported = false ∧
    (cardMisuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, creditCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes }).supported = false ∧
    (cardMisuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, abusesCardPossibility := .yes, damagesIssuer := .yes }).supported = false ∧
    (cardMisuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, damagesIssuer := .yes }).supported = false ∧
    openBranch (cardMisuseRule { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, creditCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes, damagesIssuer := .unknown }) = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "embezzlement-details"
  title := "Untreue und Mißbrauch von Scheck- und Kreditkarten (§§ 266, 266b StGB)"
  cases := [
    exampleCase "un-missbrauch-dispose-basic" "Die Befugnis ist durch Rechtsgeschäft eingeräumt, über fremdes Vermögen zu verfügen; sie wird mißbraucht und dadurch entsteht dem Betreuten ein Nachteil." base,
    exampleCase "un-missbrauch-bind-by-law" "Die Befugnis ist durch Gesetz eingeräumt, einen anderen zu verpflichten; sie wird mißbraucht und dadurch entsteht dem Betreuten ein Nachteil." { base with authorityByLaw := .yes, authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, powerToBindAnother := .yes },
    exampleCase "un-missbrauch-by-official-order" "Die Befugnis ist durch behördlichen Auftrag eingeräumt, über fremdes Vermögen zu verfügen; sie wird mißbraucht und dadurch entsteht dem Betreuten ein Nachteil." { base with authorityByOfficialOrder := .yes, authorityByLegalTransaction := .no },
    exampleCase "un-missbrauch-no-authority-source" "Die Befugnis ist weder durch Gesetz noch durch behördlichen Auftrag noch durch Rechtsgeschäft eingeräumt; Mißbrauch und Nachteil sind festgestellt." { base with authorityByLegalTransaction := .no },
    exampleCase "un-missbrauch-no-authority-content" "Die Befugnis besteht weder im Verfügen über fremdes Vermögen noch im Verpflichten eines anderen; Einräumung, Mißbrauch und Nachteil sind festgestellt." { base with powerToDisposeOfForeignAssets := .no },
    exampleCase "un-missbrauch-no-abuse" "Die Befugnis ist durch Rechtsgeschäft eingeräumt, über fremdes Vermögen zu verfügen; ein Mißbrauch ist nicht festgestellt, ein Nachteil ist festgestellt." { base with abusesAuthority := .no },
    exampleCase "un-missbrauch-no-disadvantage" "Die Befugnis wird mißbraucht, aber ein dadurch verursachter Nachteil des Betreuten ist nicht festgestellt." { base with causesDisadvantageToPrincipal := .no },
    exampleCase "un-missbrauch-disadvantage-open" "Die Befugnis wird mißbraucht; ob dadurch ein Nachteil des Betreuten entsteht, ist ungeklärt." { base with causesDisadvantageToPrincipal := .unknown },
    exampleCase "un-treubruch-fiduciary-relationship" "Kraft eines Treueverhältnisses obliegt die Pflicht, fremde Vermögensinteressen wahrzunehmen; sie wird verletzt und dadurch entsteht dem Betreuten ein Nachteil." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByFiduciaryRelationship := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes },
    exampleCase "un-treubruch-by-official-order" "Kraft behördlichen Auftrags obliegt die Pflicht, fremde Vermögensinteressen wahrzunehmen; sie wird verletzt und dadurch entsteht dem Betreuten ein Nachteil." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByOfficialOrder := .yes, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes },
    exampleCase "un-treubruch-no-breach" "Kraft Gesetzes obliegt die Pflicht, fremde Vermögensinteressen wahrzunehmen; eine Pflichtverletzung ist nicht festgestellt, ein Nachteil ist festgestellt." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByLaw := .yes, dutyToSafeguardForeignAssetInterests := .yes },
    exampleCase "un-treubruch-duty-source-open" "Die Pflicht, fremde Vermögensinteressen wahrzunehmen, wird verletzt und verursacht einen Nachteil; ob die Pflicht kraft Gesetzes, behördlichen Auftrags, Rechtsgeschäfts oder eines Treueverhältnisses obliegt, ist ungeklärt." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, dutySourceByLegalTransaction := .unknown, dutyToSafeguardForeignAssetInterests := .yes, breachesDuty := .yes },
    exampleCase "un-card-cheque-basic" "Durch Überlassung einer Scheckkarte ist die Möglichkeit eingeräumt, den Aussteller zu einer Zahlung zu veranlassen; sie wird mißbraucht und der Aussteller wird dadurch geschädigt." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes, damagesIssuer := .yes },
    exampleCase "un-card-credit-no-damage" "Durch Überlassung einer Kreditkarte ist die Möglichkeit eingeräumt, den Aussteller zu einer Zahlung zu veranlassen; sie wird mißbraucht, aber eine Schädigung des Ausstellers ist nicht festgestellt." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, creditCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes },
    exampleCase "un-card-no-payment-possibility" "Durch Überlassung einer Scheckkarte ist eine Möglichkeit eingeräumt; sie besteht nicht darin, den Aussteller zu einer Zahlung zu veranlassen, wird aber mißbraucht und schädigt den Aussteller." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, chequeCardHandedOver := .yes, abusesCardPossibility := .yes, damagesIssuer := .yes },
    exampleCase "un-card-damage-open" "Die durch Überlassung einer Kreditkarte eingeräumte Möglichkeit, den Aussteller zu einer Zahlung zu veranlassen, wird mißbraucht; ob der Aussteller dadurch geschädigt wird, ist ungeklärt." { base with authorityByLegalTransaction := .no, powerToDisposeOfForeignAssets := .no, abusesAuthority := .no, causesDisadvantageToPrincipal := .no, creditCardHandedOver := .yes, possibilityToCauseIssuerPayment := .yes, abusesCardPossibility := .yes, damagesIssuer := .unknown }] }

end GermanLegalLean.StGB.EmbezzlementDetails
