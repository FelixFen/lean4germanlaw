import GermanLegalLean.Statutes.BGB.MarriageContracts

namespace GermanLegalLean.BGB.MarriageContractPensions

open FamilySupport MarriageContracts

inductive ArrangementKind where
  | integratedIntoPropertyRules
  | fullyOrPartlyExcluded
  | reservedForPostDivorceEqualization
  | other (description : String)
  deriving Repr

def ArrangementKind.label : ArrangementKind → String
  | .integratedIntoPropertyRules => "Einbeziehung in die Regelung der ehelichen Vermögensverhältnisse"
  | .fullyOrPartlyExcluded => "Ausschluss im vereinbarten Umfang"
  | .reservedForPostDivorceEqualization => "Vorbehalt für Ausgleichsansprüche nach der Scheidung"
  | .other name => name

structure ProviderApproval where
  provision : String
  provider : String
  pensionRight : String
  effectiveConsent : Evidence := .unknown
  deriving Repr

inductive RightsPlan where
  | noTransfersOrEstablishment (checked : Evidence)
  | transferOrEstablish (pensionRight : String) (affectedProviders : List ProviderApproval)
      (allAffectedProvidersIdentified legalRulesAllowThisRight : Evidence)
  | unknown | disputed
  deriving Repr

def RightsPlan.permitted (r : RightsPlan) (clause : String) : Guard :=
  match r with
  | .noTransfersOrEstablishment checked =>
    if checked == .no then gap pensionSource "Bei Übertragung oder Begründung muss das konkrete Anrecht mit den betroffenen Versorgungsträgern geprüft werden"
    else fact pensionSource "Die Vereinbarung überträgt und begründet keine Anrechte" checked
  | .transferOrEstablish right providers complete law => .all [
    .check "Das Anrecht und die betroffenen Versorgungsträger sind individuell erfasst"
      (!right.isEmpty && !providers.isEmpty && (providers.map (·.provider)).Nodup),
    fact pensionSource "Die Liste erfasst sämtliche betroffenen Versorgungsträger" complete,
    fact pensionSource "Die maßgeblichen Regelungen lassen die Übertragung oder Begründung dieses Anrechts zu" law,
    .all (providers.map fun p => .all [
      .check "Zustimmung betrifft denselben Versorgungsträger, dieselbe Klausel und dieselbe Rechtsposition"
        (p.provision == clause && p.pensionRight == right && !p.provider.isEmpty),
      fact pensionSource s!"Der Versorgungsträger {p.provider} hat in diesem Umfang wirksam zugestimmt" p.effectiveConsent])]
  | .unknown => gap pensionSource "Übertragung oder Begründung von Anrechten und mögliche Zustimmungserfordernisse sind ermittelt"
  | .disputed => fact pensionSource "Anrechtsübertragung, Anrechtsbegründung oder erforderliche Zustimmung ist streitig" .disputed

structure PensionArrangement where
  contract : String
  clause : String
  item : String
  kind : ArrangementKind
  concernsPensionEqualizationInThisAgreement : Evidence := .unknown
  legallyDefinedArrangementScope : Evidence := .unknown
  form : FormRoute
  contentControlSatisfied : Evidence := .unknown
  exerciseControlSatisfied : Evidence := .unknown
  rights : RightsPlan
  remainingValidityAndEnforceability : Evidence := .unknown
  deriving Repr

def PensionArrangement.referred (p : PensionArrangement) (c : Contract) : Guard := .all [
  c.covers pensionSource,.check "Versorgungsausgleichsregel, Klausel und Ehevertrag sind bestimmt"
    (p.contract == c.id && !p.clause.isEmpty && !p.item.isEmpty),
  fact pensionSource "Gerade diese ehevertragliche Klausel betrifft den Versorgungsausgleich" p.concernsPensionEqualizationInThisAgreement]

def PensionArrangement.definedKind (p : PensionArrangement) (c : Contract) : Guard := .all [
  p.referred c,
  .check "Der konkrete Regelungsinhalt über den Versorgungsausgleich ist bezeichnet" !p.kind.label.isEmpty,
  fact pensionSource "Die bezeichnete Regelung entspricht in diesem Umfang dem gesetzlich zulässigen Gestaltungstyp des § 6 VersAusglG"
    p.legallyDefinedArrangementScope]

def PensionArrangement.courtBound (p : PensionArrangement) (c : Contract) : Guard := .all [
  p.definedKind c,p.form.satisfied c,p.rights.permitted p.clause,
  fact pensionSource "Die konkrete Versorgungsausgleichsregel hält der Inhaltskontrolle stand" p.contentControlSatisfied,
  fact pensionSource "Die Anwendung der konkreten Versorgungsausgleichsregel hält der Ausübungskontrolle stand" p.exerciseControlSatisfied,
  fact pensionSource "Die übrigen Wirksamkeits- und Durchsetzungsvoraussetzungen einschließlich etwa einschlägiger Zustimmungen sind erfüllt"
    p.remainingValidityAndEnforceability]

def PensionArrangement.rules (p : PensionArrangement) (c : Contract) : List (Branch String) :=
  let subject := c.marriage.marriage ++ " / " ++ c.id ++ " / " ++ p.clause ++ " / " ++ p.item
  [emit "versorgungsausgleich-abschnitte-6-und-8-versausglg-anwendbar" subject
    "Für die bezeichnete Versorgungsausgleichsvereinbarung gelten §§ 6 und 8 VersAusglG."
    [pensionSource] (p.referred c) c.signed.time,
   emit "gestaltung-des-versorgungsausgleichs-im-zugeordneten-umfang" subject
    s!"Der prüfbare Gestaltungstyp ist {p.kind.label}."
    [pensionSource] (p.definedKind c) c.signed.time,
   emit "anrechtsregelung-beruecksichtigt-zulassung-und-traegerkonsens" subject
    "Die Voraussetzungen für eine etwaige Übertragung oder Begründung von Anrechten sind im konkreten Ergebnis berücksichtigt."
    [pensionSource] (.all [p.referred c,p.rights.permitted p.clause]) c.signed.time,
   emit "gericht-an-zulaessige-versorgungsausgleichsvereinbarung-gebunden" subject
    "Das Familiengericht ist an die bezeichnete Vereinbarung im zugeordneten Umfang gebunden, weil die geprüften Wirksamkeits- und Durchsetzungshindernisse fehlen."
    [pensionSource] (p.courtBound c) none]

end GermanLegalLean.BGB.MarriageContractPensions
