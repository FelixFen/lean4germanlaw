import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.OrderCatalogue

open BGB (Branch Package PackageCase)

abbrev introSource := "gewschg.1.1.court-may-in-particular-order-omission"
abbrev noEnteringSource := "gewschg.1.1.order.no-entering-dwelling"
abbrev noStayingSource := "gewschg.1.1.order.no-staying-near-dwelling"
abbrev noGoingSource := "gewschg.1.1.order.no-going-to-other-places"
abbrev noContactSource := "gewschg.1.1.order.no-contact"
abbrev noMeetingSource := "gewschg.1.1.order.no-bringing-about-meeting"
abbrev exceptionSource := "gewschg.1.1.only-if-not-required-for-legitimate-interests"

/-- Die in § 1 Abs. 1 Satz 3 Nr. 1 bis 5 beispielhaft genannten Anordnungsarten.
    „Insbesondere“ ist nicht abschließend; diese Aufzählung bildet nur den
    gesetzlichen Katalog ab. -/
inductive OrderKind where
  | noEnteringDwelling
  | noStayingNearDwelling
  | noGoingToOtherPlaces
  | noContact
  | noMeeting
  deriving BEq, DecidableEq, Repr

/-- Nummer in § 1 Abs. 1 Satz 3. -/
def OrderKind.number : OrderKind → Nat
  | .noEnteringDwelling => 1
  | .noStayingNearDwelling => 2
  | .noGoingToOtherPlaces => 3
  | .noContact => 4
  | .noMeeting => 5

def OrderKind.numberText (kind : OrderKind) : String := s!"Nr. {kind.number}"

/-- Wortlautnaher Inhalt der jeweiligen Anordnung (Infinitivgruppe). -/
def OrderKind.text : OrderKind → String
  | .noEnteringDwelling => "die Wohnung der verletzten Person zu betreten"
  | .noStayingNearDwelling => "sich in einem bestimmten Umkreis der Wohnung der verletzten Person aufzuhalten"
  | .noGoingToOtherPlaces => "zu bestimmende andere Orte aufzusuchen, an denen sich die verletzte Person regelmäßig aufhält"
  | .noContact => "Verbindung zur verletzten Person, auch unter Verwendung von Fernkommunikationsmitteln, aufzunehmen"
  | .noMeeting => "Zusammentreffen mit der verletzten Person herbeizuführen"

/-- Quellenkennung der jeweiligen Nummer. -/
def OrderKind.source : OrderKind → String
  | .noEnteringDwelling => noEnteringSource
  | .noStayingNearDwelling => noStayingSource
  | .noGoingToOtherPlaces => noGoingSource
  | .noContact => noContactSource
  | .noMeeting => noMeetingSource

structure Facts where
  injured : String
  perpetrator : String
  kind : OrderKind
  /-- Nur für Nummer 2 illustrativ: ein bestimmter Umkreis in Metern als Eingabe.
      Das Gesetz nennt keine Zahl. -/
  radiusMeters : Nat := 0
  /-- Voraussetzung einer gerichtlichen Maßnahme nach § 1 Abs. 1 Satz 1 als Eingabe;
      sie wird in diesem Paket nicht selbst modelliert. -/
  courtMeasureBasis : Evidence := .unknown
  /-- Die konkrete Anordnungsart ist zur Abwendung weiterer Verletzungen erforderlich. -/
  kindRequired : Evidence := .unknown
  /-- Die Anordnung ist zur Wahrnehmung berechtigter Interessen erforderlich. -/
  legitimateInterestRequired : Evidence := .unknown
  deriving Repr

/-- Anordnung eines Katalogfalls: Maßnahmengrundlage und Erforderlichkeit der
    konkreten Art sind belegt, die Erforderlichkeit für berechtigte Interessen
    ist verneint belegt. -/
def Facts.applies (f : Facts) (kind : OrderKind) : Guard := .all [
  .fact "Die Voraussetzungen einer gerichtlichen Maßnahme nach § 1 Abs. 1 Satz 1 liegen vor"
    f.courtMeasureBasis [introSource],
  .fact s!"Die Anordnung nach {kind.numberText} ist zur Abwendung weiterer Verletzungen erforderlich"
    f.kindRequired [kind.source],
  .deny (.fact "Die Anordnung ist zur Wahrnehmung berechtigter Interessen erforderlich"
    f.legitimateInterestRequired [exceptionSource])]

/-- Ausnahme des § 1 Abs. 1 Satz 3 („soweit ...“): die Anordnung unterbleibt
    insoweit, als sie zur Wahrnehmung berechtigter Interessen erforderlich ist. -/
def Facts.legitimateException (f : Facts) : Guard := .all [
  .fact "Die Voraussetzungen einer gerichtlichen Maßnahme nach § 1 Abs. 1 Satz 1 liegen vor"
    f.courtMeasureBasis [introSource],
  .fact "Die Anordnung ist zur Wahrnehmung berechtigter Interessen erforderlich"
    f.legitimateInterestRequired [exceptionSource]]

def Facts.outcomeFor (f : Facts) (kind : OrderKind) : String :=
  match kind with
  | .noStayingNearDwelling =>
      if f.radiusMeters > 0 then
        s!"Das Gericht kann insbesondere anordnen, dass {f.perpetrator} es unterlässt, sich in einem bestimmten Umkreis von {f.radiusMeters} Metern um die Wohnung von {f.injured} aufzuhalten."
      else
        s!"Das Gericht kann insbesondere anordnen, dass {f.perpetrator} es unterlässt, {kind.text}."
  | _ => s!"Das Gericht kann insbesondere anordnen, dass {f.perpetrator} es unterlässt, {kind.text}."

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-1-1-no-entering-dwelling",
      [introSource, OrderKind.noEnteringDwelling.source, exceptionSource], f.perpetrator,
      f.outcomeFor OrderKind.noEnteringDwelling,
      .all [.check "Die gewählte Anordnungsart ist Nummer 1" (f.kind == OrderKind.noEnteringDwelling),
        f.applies OrderKind.noEnteringDwelling], none⟩,
   ⟨"gewschg-1-1-no-staying-near-dwelling",
      [introSource, OrderKind.noStayingNearDwelling.source, exceptionSource], f.perpetrator,
      f.outcomeFor OrderKind.noStayingNearDwelling,
      .all [.check "Die gewählte Anordnungsart ist Nummer 2" (f.kind == OrderKind.noStayingNearDwelling),
        .check "Für Nummer 2 ist ein bestimmter Umkreis über 0 Metern angegeben" (f.radiusMeters > 0),
        f.applies OrderKind.noStayingNearDwelling], none⟩,
   ⟨"gewschg-1-1-no-going-to-other-places",
      [introSource, OrderKind.noGoingToOtherPlaces.source, exceptionSource], f.perpetrator,
      f.outcomeFor OrderKind.noGoingToOtherPlaces,
      .all [.check "Die gewählte Anordnungsart ist Nummer 3" (f.kind == OrderKind.noGoingToOtherPlaces),
        f.applies OrderKind.noGoingToOtherPlaces], none⟩,
   ⟨"gewschg-1-1-no-contact",
      [introSource, OrderKind.noContact.source, exceptionSource], f.perpetrator,
      f.outcomeFor OrderKind.noContact,
      .all [.check "Die gewählte Anordnungsart ist Nummer 4" (f.kind == OrderKind.noContact),
        f.applies OrderKind.noContact], none⟩,
   ⟨"gewschg-1-1-no-bringing-about-meeting",
      [introSource, OrderKind.noMeeting.source, exceptionSource], f.perpetrator,
      f.outcomeFor OrderKind.noMeeting,
      .all [.check "Die gewählte Anordnungsart ist Nummer 5" (f.kind == OrderKind.noMeeting),
        f.applies OrderKind.noMeeting], none⟩,
   ⟨"gewschg-1-1-legitimate-exception",
      [introSource, exceptionSource], f.perpetrator,
      "Anordnung unterbleibt insoweit, als sie zur Wahrnehmung berechtigter Interessen erforderlich ist.",
      f.legitimateException, none⟩]

namespace Examples

def base : Facts := {
  injured := "Anna verletzt"
  perpetrator := "Tim Täter"
  kind := .noEnteringDwelling
  radiusMeters := 0
  courtMeasureBasis := .yes
  kindRequired := .yes
  legitimateInterestRequired := .no }

def nr1 : Facts := base

def nr2 : Facts := { base with kind := .noStayingNearDwelling, radiusMeters := 50 }

def nr3 : Facts := { base with kind := .noGoingToOtherPlaces }

def nr4 : Facts := { base with kind := .noContact }

def nr5 : Facts := { base with kind := .noMeeting }

def legitimateRequired : Facts := { base with legitimateInterestRequired := .yes }

def basisUnknown : Facts := { base with courtMeasureBasis := .unknown }

def kindNotRequired : Facts := { base with kindRequired := .no }

theorem order_kind_numbers_texts_and_sources :
    OrderKind.noEnteringDwelling.number = 1 ∧
    OrderKind.noStayingNearDwelling.number = 2 ∧
    OrderKind.noGoingToOtherPlaces.number = 3 ∧
    OrderKind.noContact.number = 4 ∧
    OrderKind.noMeeting.number = 5 ∧
    OrderKind.noEnteringDwelling.numberText = "Nr. 1" ∧
    OrderKind.noMeeting.numberText = "Nr. 5" ∧
    OrderKind.noEnteringDwelling.text =
      "die Wohnung der verletzten Person zu betreten" ∧
    OrderKind.noStayingNearDwelling.text =
      "sich in einem bestimmten Umkreis der Wohnung der verletzten Person aufzuhalten" ∧
    OrderKind.noGoingToOtherPlaces.text =
      "zu bestimmende andere Orte aufzusuchen, an denen sich die verletzte Person regelmäßig aufhält" ∧
    OrderKind.noContact.text =
      "Verbindung zur verletzten Person, auch unter Verwendung von Fernkommunikationsmitteln, aufzunehmen" ∧
    OrderKind.noMeeting.text =
      "Zusammentreffen mit der verletzten Person herbeizuführen" ∧
    OrderKind.noEnteringDwelling.source = noEnteringSource ∧
    OrderKind.noStayingNearDwelling.source = noStayingSource ∧
    OrderKind.noGoingToOtherPlaces.source = noGoingSource ∧
    OrderKind.noContact.source = noContactSource ∧
    OrderKind.noMeeting.source = noMeetingSource := by
  decide

theorem no_entering_dwelling_supported :
    (nr1.applies OrderKind.noEnteringDwelling).established = true ∧
    (nr1.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-no-entering-dwelling"] := by
  decide

theorem no_staying_near_dwelling_supported :
    (nr2.applies OrderKind.noStayingNearDwelling).established = true ∧
    nr2.radiusMeters = 50 ∧
    (nr2.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-no-staying-near-dwelling"] := by
  decide

theorem no_going_to_other_places_supported :
    (nr3.applies OrderKind.noGoingToOtherPlaces).established = true ∧
    (nr3.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-no-going-to-other-places"] := by
  decide

theorem no_contact_supported :
    (nr4.applies OrderKind.noContact).established = true ∧
    (nr4.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-no-contact"] := by
  decide

theorem no_bringing_about_meeting_supported :
    (nr5.applies OrderKind.noMeeting).established = true ∧
    (nr5.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-no-bringing-about-meeting"] := by
  decide

theorem legitimate_interest_required_refutes_catalogue_and_supports_exception :
    (legitimateRequired.applies OrderKind.noEnteringDwelling).established = false ∧
    (legitimateRequired.applies OrderKind.noEnteringDwelling).established false = true ∧
    legitimateRequired.legitimateException.established = true ∧
    (legitimateRequired.findings.filter Branch.supported).map (fun branch => branch.id) =
      ["gewschg-1-1-legitimate-exception"] := by
  decide

theorem unknown_court_measure_basis_is_open :
    (basisUnknown.applies OrderKind.noEnteringDwelling).established = false ∧
    (basisUnknown.applies OrderKind.noEnteringDwelling).established false = false ∧
    (basisUnknown.findings.filter Branch.supported).map (fun branch => branch.id) = [] := by
  decide

theorem kind_not_required_refutes_catalogue :
    (kindNotRequired.applies OrderKind.noEnteringDwelling).established = false ∧
    (kindNotRequired.applies OrderKind.noEnteringDwelling).established false = true ∧
    (kindNotRequired.findings.filter Branch.supported).map (fun branch => branch.id) = [] := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"gewschg-1-" ++ id, description, f.findings, none, [],
    ["Die gerichtliche Maßnahme, die Erforderlichkeit der konkreten Anordnung und die berechtigten Interessen sind als Evidence festgestellt oder offen; der Umkreis bei Nummer 2 ist eine Eingabe in Metern."]⟩

def cases : List PackageCase := [
  demo "no-entering-dwelling" "Das Gericht ordnet nach Nummer 1 an, die Wohnung nicht zu betreten." nr1,
  demo "no-staying-near-dwelling" "Das Gericht ordnet nach Nummer 2 an, sich nicht in einem Umkreis von 50 Metern um die Wohnung aufzuhalten." nr2,
  demo "no-going-to-other-places" "Das Gericht ordnet nach Nummer 3 an, bestimmte andere regelmäßige Aufenthaltsorte nicht aufzusuchen." nr3,
  demo "no-contact" "Das Gericht ordnet nach Nummer 4 an, keine Verbindung aufzunehmen." nr4,
  demo "no-bringing-about-meeting" "Das Gericht ordnet nach Nummer 5 an, kein Zusammentreffen herbeizuführen." nr5,
  demo "legitimate-interest-required" "Die Anordnung ist zur Wahrnehmung berechtigter Interessen erforderlich; der Katalog greift nicht, die Ausnahme trägt." legitimateRequired,
  demo "basis-unknown" "Die Voraussetzungen der gerichtlichen Maßnahme sind offen; die Anordnung nach Nummer 1 ist weder belegt noch widerlegt." basisUnknown,
  demo "kind-not-required" "Die Anordnung nach Nummer 1 ist nicht erforderlich; sie wird widerlegt." kindNotRequired
]

end Examples

def package : Package := ⟨"order-catalogue", "Anordnungen nach § 1 Abs. 1 Satz 3 GewSchG", Examples.cases⟩

end GermanLegalLean.GewSchG.OrderCatalogue
