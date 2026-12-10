import GermanLegalLean.Statutes.HGB.CommercialOrderInstrument

namespace GermanLegalLean.HGB.OrderInstrumentFormalities

open CommercialOrderInstrument (Instrument)

abbrev formSource := "hgb.365.1.endorsement-form"
abbrev blankSource := "hgb.365.1.blank-endorsement-options"
abbrev holderSource := "hgb.365.1.apparent-holder-legitimation"
abbrev reviewSource := "hgb.365.1.debtor-checks-series"
abbrev returnSource := "hgb.365.1.return-of-lost-document"
abbrev cancellationSource := "hgb.365.2.1.cancellation-procedure"
abbrev provisionalSource := "hgb.365.2.2.performance-with-security"

inductive Placement where
  | front | reverse | attachedSheet | detachedSheet | unresolved
  deriving Repr

inductive Recipient where
  | named (person : String) | blank | unresolved
  deriving Repr

structure Endorsement where
  maker : String
  recipient : Recipient
  placement : Placement
  signed : Evidence
  bareSignature : Evidence
  crossedOut : Bool := false
  signatureApparent : Evidence := .yes
  deriving Repr

def Placement.isOnDocument (placement : Placement) : Guard :=
  match placement with
  | .front | .reverse | .attachedSheet => .top
  | .detachedSheet => .bottom
  | .unresolved => .fact "Indossament auf der Urkunde oder auf ihrem Anhang" .unknown [formSource]

def Placement.supportsBareSignature (placement : Placement) : Guard :=
  match placement with
  | .reverse | .attachedSheet => .top
  | .front | .detachedSheet => .bottom
  | .unresolved => .fact "Bloße Unterschrift auf der Rückseite oder auf dem Anhang" .unknown [formSource]

def Endorsement.form (e : Endorsement) (i : Instrument) : Guard := .all [
  i.transferable,
  .check "Der Indossant ist bezeichnet" (!e.maker.isEmpty),
  e.placement.isOnDocument,
  .fact "Das Indossament ist vom Indossanten unterschrieben" e.signed [formSource],
  match e.recipient with
  | .named person => .check "Der benannte Indossatar ist bestimmbar" (!person.isEmpty)
  | .blank => .any [
    .deny (.fact "Das Blankoindossament besteht nur aus der Unterschrift" e.bareSignature [formSource]),
    e.placement.supportsBareSignature]
  | .unresolved => .fact "Ein benanntes oder ein Blankoindossament ist identifiziert" .unknown [formSource]]

inductive BlankAction where
  | fillOwnName | fillAnotherName | endorseNamed | endorseBlank | deliverWithoutEndorsement | other | unresolved
  deriving Repr

def Endorsement.blankOption (e : Endorsement) (i : Instrument) (action : BlankAction) : Guard := .all [
  e.form i,
  .check "Das Blankoindossament ist nicht ausgestrichen" (!e.crossedOut),
  match e.recipient with
  | .blank => .top
  | .named _ => .bottom
  | .unresolved => .fact "Ein Blankoindossament liegt vor" .unknown [blankSource],
  match action with
  | .fillOwnName | .fillAnotherName | .endorseNamed | .endorseBlank | .deliverWithoutEndorsement => .top
  | .other => .bottom
  | .unresolved => .fact "Der Inhaber wählt eine gesetzlich aufgeführte Verfügung" .unknown [blankSource]]

def Recipient.matches (r : Recipient) (actor : String) : Guard := .all [
  .check "Die Person ist identifiziert" (!actor.isEmpty),
  match r with
  | .named person => .check "Der Name stimmt mit der Kette überein" (actor == person)
  | .blank => .top
  | .unresolved => .fact "Der Eintrag passt zur formellen Kette" .unknown [holderSource]]

def Endorsement.apparentForm (e : Endorsement) : Guard := .all [
  e.placement.isOnDocument,
  .fact "Das Indossament weist äußerlich eine Unterschrift aus" e.signatureApparent [holderSource],
  match e.recipient with
  | .blank => .any [
    .deny (.fact "Das Indossament erscheint als bloße Unterschrift" e.bareSignature [holderSource]),
    e.placement.supportsBareSignature]
  | .named target => .check "Der bezeichnete Indossatar ist bestimmbar" (!target.isEmpty)
  | .unresolved => .fact "Die sichtbare Bezeichnung des Indossatars ist ungeklärt" .unknown [holderSource]]

def apparentChain (entry : Recipient) (endorsements : List Endorsement) (holder : String) : Guard :=
  match endorsements with
  | [] => entry.matches holder
  | e :: tail =>
    if e.crossedOut then apparentChain entry tail holder
    else .all [e.apparentForm, entry.matches e.maker, apparentChain e.recipient tail holder]

structure Holding where
  instrument : Instrument
  originalPayee : String
  endorsements : List Endorsement
  holder : String
  possession : Evidence
  payingDebtor : Evidence
  documentPreviouslyLost : Evidence
  acquiredInBadFaith : Evidence
  grossNegligenceOnAcquisition : Evidence
  deriving Repr

def Holding.legitimated (h : Holding) : Guard := .all [
  h.instrument.transferable,
  .fact "Der Inhaber hat die Urkunde in Händen" h.possession [holderSource],
  apparentChain (.named h.originalPayee) h.endorsements h.holder]

def Holding.blankAction (h : Holding) (action : BlankAction) : Guard := .all [
  h.legitimated,
  match (h.endorsements.filter fun e => !e.crossedOut).getLast? with
  | some e => e.blankOption h.instrument action
  | none => .bottom]

def Holding.chainCheckRequired (h : Holding) : Guard := .all [
  h.instrument.transferable,
  .fact "Der Schuldner leistet auf die vorgelegte Urkunde" h.payingDebtor [reviewSource]]

def Holding.signatureAuthenticationExcused (h : Holding) : Guard := h.chainCheckRequired

def Holding.returnRequired (h : Holding) : Guard := .all [
  h.legitimated,
  .fact "Die Urkunde ist dem früheren Inhaber abhandengekommen" h.documentPreviouslyLost [returnSource],
  .any [
    .fact "Der neue Inhaber hat die Urkunde bösgläubig erworben" h.acquiredInBadFaith [returnSource],
    .fact "Dem neuen Inhaber fällt bei Erwerb grobe Fahrlässigkeit zur Last" h.grossNegligenceOnAcquisition [returnSource]]]

inductive Casualty where
  | destroyed | lost | stillAvailable | unresolved
  deriving Repr

structure Proceeding where
  instrument : Instrument
  casualty : Casualty
  publicNoticeOpened : Evidence
  declarationPending : Evidence
  claimantEntitled : Evidence
  securityUntilCancellation : Evidence
  demandAccordingToInstrument : Evidence
  deriving Repr

def Proceeding.cancellable (p : Proceeding) : Guard := .all [
  p.instrument.transferable,
  match p.casualty with
  | .destroyed | .lost => .top
  | .stillAvailable => .bottom
  | .unresolved => .fact "Die Urkunde ist vernichtet oder abhandengekommen" .unknown [cancellationSource]]

def Proceeding.provisionalPerformance (p : Proceeding) : Guard := .all [
  p.cancellable,
  .fact "Das Aufgebotsverfahren ist eingeleitet" p.publicNoticeOpened [provisionalSource],
  .fact "Die Kraftloserklärung steht noch aus" p.declarationPending [provisionalSource],
  .fact "Der Anspruchsteller ist Berechtigter" p.claimantEntitled [provisionalSource],
  .fact "Sicherheit bis zur Kraftloserklärung ist bestellt" p.securityUntilCancellation [provisionalSource],
  .fact "Leistung wird nach Maßgabe der Urkunde verlangt" p.demandAccordingToInstrument [provisionalSource]]

end GermanLegalLean.HGB.OrderInstrumentFormalities
