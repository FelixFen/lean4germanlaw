import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements
import GermanLegalLean.Statutes.BGB.PaymentTermsMandatory

namespace GermanLegalLean.BGB.PaymentFrameworkProtection

open PaidBusinessManagement (gap fact)
open PaymentTermsMandatory (Clause OtherPermission)

structure Position where
  letter : Char
  paragraph : Nat
  sentence : Nat
  deriving Repr

structure Departure where
  clause : Clause
  ruleContext : PaymentInformationTerritory.Context
  otherPermission : OtherPermission
  exactAct : String
  coversThisParticularEffect : Evidence := .unknown
  deriving Repr

def Departure.displaces (d : Departure) (c : PaymentServiceAgreements.Context) (position : Position) (scope : String)
    (boundAt : Tick) : Guard :=
  let src := PaymentTermsMandatory.mandatorySource
  if d.clause.scope != c.scope || d.exactAct != scope then
    gap src "Mögliche Abbedingung für die konkrete Rahmenvertragsfrage und denselben Vorgang"
  else .all [
    .check "Abrede betrifft denselben Rahmenvertrag, Entscheidungspunkt und die abgegrenzte Rechtsposition"
      (d.ruleContext.contract.ref == c.scope && d.ruleContext.asOf.tick? == c.evaluated.tick? &&
        d.ruleContext.contract.concluded.name == c.contract.concluded.name &&
        d.ruleContext.contract.concluded.atTime == c.contract.concluded.atTime &&
        match d.clause.target.location with
        | .payment675 letter => letter == position.letter &&
          d.clause.target.paragraph.all (· == position.paragraph) &&
          d.clause.target.sentence.all (· == position.sentence)
        | _ => false),
    .check "Abrede war bis zum betroffenen Vorgang vereinbart" (d.clause.agreed.atTime ≤ boundAt),
    .check "Vereinbarter Effekt besteht in der Nichtanwendung der genau bezeichneten Regel"
      d.clause.effect.excludesNorm,
    fact src "Abrede deckt gerade die geprüfte Auswirkung vollständig oder im angegebenen Umfang"
      d.coversThisParticularEffect,
    d.clause.permittedDespiteDisadvantage d.ruleContext d.otherPermission]

inductive Application where
  | ordinary (noValidDepartureForThisPosition : Evidence)
  | possibleDeparture (evaluation : Departure)
  | unknown | disputed
  deriving Repr

def Application.provenDeparture (a : Application) (c : PaymentServiceAgreements.Context) (position : Position)
    (scope : String) (boundAt : Tick) : Guard :=
  match a with
  | .possibleDeparture evaluation => evaluation.displaces c position scope boundAt
  | .ordinary _ => .bottom
  | .unknown => gap PaymentTermsMandatory.mandatorySource "Rechtswirksam vereinbarte Abweichung von der gesetzlichen Schutzposition"
  | .disputed => fact PaymentTermsMandatory.mandatorySource "Rechtswirksamkeit der Abweichung ist streitig" .disputed

def Application.inStatutoryForm (a : Application) (c : PaymentServiceAgreements.Context) (position : Position) (scope : String)
    (boundAt : Tick) : Guard :=
  let src := PaymentTermsMandatory.mandatorySource
  match a with
  | .ordinary clear => fact src "Die genau bezeichnete Rahmenvertragsregel ist im konkreten Fall als anwendbar festgestellt" clear
  | .possibleDeparture evaluation => .deny (evaluation.displaces c position scope boundAt)
  | .unknown => gap src "Anwendung der gesetzlichen Grundlage oder wirksam vereinbarte Ausnahme für diese einzelne Rechtsposition"
  | .disputed => fact src "Abweichung von der gesetzlichen Rahmenvertragsregel ist streitig" .disputed

end GermanLegalLean.BGB.PaymentFrameworkProtection
