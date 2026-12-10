import GermanLegalLean.Statutes.BGB.UsufructPrescriptionThirdEffects

namespace GermanLegalLean.BGB.UsufructPrescriptionThirdEffects

open PerformanceBreach (Occurrence)
open UsufructEstablishmentAndDuties (UsufructPrescription)

namespace Cases

def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩

def start : Occurrence := event "Ausübung der Ziehwinde als eigenes Nießbrauchsrecht" 10
def completed : Occurrence := event "Ersitzung des Nießbrauchs an der Ziehwinde vollendet" 50

def use : UsufructPrescription := {
  thing := ⟨"Handbetriebene Ziehwinde Z-71",.movable⟩
  right := "Nießbrauch N-18"
  claimant := "Tilda Fischer"
  asOf := 80
  began := start
  exercisedAsOwnUsufruct := .yes
  initialGoodFaithAboutUsufruct := .yes
  completion := ⟨some completed,.yes⟩
  correspondingCalendarAndContinuity := .yes
  laterKnowledgeOfLackOfUsufruct := ⟨none,.yes⟩ }

def pledge : ThirdRight :=
  ⟨use.thing.id,"Pfandrecht P-62","Bank Ebersried",.pledge,"Einsatz der Winde für den Holztransport",
    event "Belegte Bestellung des Pfandrechts P-62" 2,.yes⟩

def review (right : ThirdRight := pledge) (knowledge : KnowledgeHistory := .excludedThrough 50 .yes)
    (rightEnd : Occurrence := event "Eigenständiger Fristendpunkt P-62" 50)
    (effect : ThirdEffect := .priorityForUsufructInExaminedScope) : Review :=
  let clean : Review := { acquisition := use, third := right }
  let key := clean.key completed
  { clean with
    history := some ⟨key,.yes,.yes,knowledge⟩
    period := some ⟨key,rightEnd,.yes⟩
    effect := some ⟨key,effect,
      "Gesondert vorgegebene Einordnung für genau diesen Einsatz der Winde",.yes⟩ }

def typical : Review := review
def openEffect : Review := {typical with effect := none}
def adverseFaith : Review := {typical with history := typical.history.map (fun h =>
  {h with initialGoodFaithForThisRight := .no})}
def knowledgeEarly : Review := review (knowledge := .firstLater (event "Tilda erhält die Pfandurkunde" 31))
def knowledgeLate : Review := review (knowledge := .firstLater (event "Tilda erfährt erstmals vom Pfandrecht" 62))
def knowledgeFuture : Review := review (knowledge := .firstLater (event "Spätere Information in der Akte" 88))
def knowledgeUntimed : Review := review (knowledge := .firstLater (event "Kenntnis zur selben Zeitmarke" 50))
def disputedAct : Review := review (knowledge := .firstLater (event pledge.created.name 31))
def laterRight : Review := review {pledge with created := event "Pfand erstmals nach begonnenem Nießbrauch" 16}
def equalStart : Review := review {pledge with created := event "Bestellung mit gleicher Zeitmarke" 10}
def afterAcquisition : Review := review {pledge with created := event "Bestellung nach Nießbrauchserwerb" 62}
def anotherObject : Review := review {pledge with object := "Andere Seilwinde Z-18"}
def oldContract : Review := review {pledge with kind := .personalClaim, right := "Zahlungsanspruch gegen Eigentümer"}
def openPeriod : Review := {typical with period := none}
def laterPeriod : Review := review (rightEnd := event "Wegen rechtlich festgestellter Hemmung neu bestimmte Frist" 71)
def unprovenDate : Review := review (rightEnd := ⟨"Kalendervorschlag ohne Fristbeleg",71,.unknown⟩)
def aliasedAcquisition : Review := {typical with acquisition.completion :=
  ⟨some (event typical.acquisition.began.name completed.atTime),.yes⟩}
def rightEnded : Review := {typical with history := typical.history.map (fun h =>
  {h with stillExistedJustBeforeAcquisition := .no})}
def differentScope : Review := {typical with effect := typical.effect.map (fun e =>
  {e with key.scope := "Vermietung und Nutzung im Steinbruch"})}
def exactExtinction : Review := review (effect := .extinctionOfThirdRightInExaminedScope)
def openAcquisition : Review := {typical with acquisition.correspondingCalendarAndContinuity := .unknown}

def branch (r : Review) (id : String) : Option (Branch String) :=
  r.findings.find? (·.id == id)

abbrev affected := "1033-945-assessed-third-right-effect"
abbrev elapsed := "1033-945-right-period-complete"
abbrev running := "1033-945-right-period-still-running"
abbrev protectedRight := "1033-945-right-protected-by-knowledge"
abbrev dueRight := "1033-945-older-third-right"

def proven (r : Review) (id : String) : Bool := (branch r id).any (·.supported)

def refuted (r : Review) (id : String) : Bool := (branch r id).any (·.guard.established false)

def unresolved (r : Review) (id : String) : Bool :=
  (branch r id).any (fun b => !b.supported && !b.guard.established false)

def disputed (r : Review) (id : String) : Bool :=
  (branch r id).any (fun b => b.guard.gaps.any (·.evidence == .disputed))

theorem distinct_effect_and_right_identity :
    proven typical affected = true ∧
    (branch typical affected).bind Branch.eventAt = some 50 ∧
    (branch typical affected).map Branch.subject =
      some "Pfandrecht P-62 · Einsatz der Winde für den Holztransport · Bank Ebersried · Handbetriebene Ziehwinde Z-71" ∧
    typical.qualifiedEffect.any (fun b => match b.outcome with
      | .priorityForUsufructInExaminedScope => true
      | _ => false) = true ∧
    exactExtinction.qualifiedEffect.any (fun b => match b.outcome with
      | .extinctionOfThirdRightInExaminedScope => true
      | _ => false) = true ∧
    unresolved openEffect affected = true ∧
    unresolved differentScope affected = true := by
  decide +kernel

theorem prior_right_and_active_during_acquisition :
    proven typical dueRight = true ∧
    refuted laterRight dueRight = true ∧
    unresolved equalStart dueRight = true ∧
    disputed afterAcquisition dueRight = true ∧
    refuted anotherObject dueRight = true ∧
    refuted oldContract dueRight = true ∧
    refuted rightEnded dueRight = true := by
  decide +kernel

theorem known_right_does_not_deny_usufruct_acquisition :
    proven adverseFaith "usufruct-movable-prescription" = true ∧
    proven adverseFaith protectedRight = true ∧
    refuted adverseFaith affected = true ∧
    proven knowledgeEarly protectedRight = true ∧
    refuted knowledgeEarly affected = true ∧
    proven knowledgeLate affected = true ∧
    unresolved knowledgeFuture affected = true ∧
    unresolved knowledgeUntimed affected = true := by
  decide +kernel

theorem right_has_independent_time_and_known_boundaries :
    proven typical elapsed = true ∧
    proven laterPeriod "usufruct-movable-prescription" = true ∧
    proven laterPeriod running = true ∧
    refuted laterPeriod affected = true ∧
    unresolved openPeriod elapsed = true ∧
    unresolved unprovenDate elapsed = true ∧
    unresolved unprovenDate running = true := by
  decide +kernel

theorem contradictory_identifiers_prevent_consequences :
    disputed disputedAct affected = true ∧
    unresolved disputedAct affected = true ∧
    disputed aliasedAcquisition "usufruct-movable-prescription" = true ∧
    unresolved aliasedAcquisition affected = true ∧
    unresolved openAcquisition affected = true := by
  decide +kernel

def demo (id description : String) (r : Review) : PackageCase :=
  ⟨"NB-945-" ++ id,description,r.findings,some r.acquisition.asOf,[],
    ["Die Fristberechnung und tatsächliche Gutgläubigkeit werden für die konkret bezeichnete Sache rechtlich festgestellt.",
      "Die Art der Drittwirkung beruht gegebenenfalls auf der gesondert angegebenen Auslegung."]⟩

def package : Package := ⟨"usufruct-prescription-third-effects",
  "Ersessener Nießbrauch und Rechte Dritter nach § 1033 Satz 2 in Verbindung mit § 945 BGB",[
  demo "PASSENDER-VORRANG" "Der ältere, am Erwerb noch bestehende dingliche Umfang erfüllt die Voraussetzungen. Der Vorrang ist als Entscheidung zur entsprechenden Anwendung vorgegeben." typical,
  demo "WIRKUNGSUMFANG-OFFEN" "Die Pfandfrist ist erfüllt. Ohne rechtliche Einordnung bleibt die konkrete Drittwirkung offen." openEffect,
  demo "BEDINGTES-ERLOESCHEN" "Die ausdrücklich vorgegebene Auslegung beschränkt eine Erlöschensfolge auf den bezeichneten Umfang." exactExtinction,
  demo "FREMDER-WIRKUNGSUMFANG" "Die Wirkungsbeurteilung betrifft eine andere Nutzung derselben Winde." differentScope,
  demo "ANFANGS-KENNTNIS" "Die Ausübende war hinsichtlich des Pfandrechts bei Beginn nicht gutgläubig." adverseFaith,
  demo "KENNTNIS-VOR-ERWERB" "Die Ausübende erfuhr von dem Recht bei t=31 vor Erwerb bei t=50." knowledgeEarly,
  demo "KENNTNIS-NACH-ERWERB" "Die erste nachgewiesene Kenntnis bei t=62 betrifft den bereits vollendeten Vorgang." knowledgeLate,
  demo "SPAETERER-AKT-AUSSERHALB-STICHTAG" "Eine außerhalb des Bewertungszeitpunkts liegende Informationsnotiz liefert keinen früheren Kenntnisbefund." knowledgeFuture,
  demo "KENNTNIS-GLEICHE-ZEITMARKE" "Ohne konkrete Ordnung lässt dieselbe Zeitmarke Kenntnis vor oder nach Erwerb offen." knowledgeUntimed,
  demo "KENNUNG-BESTELLUNG-UND-KENNTNIS" "Für Bestellung und Kenntnis geben die Unterlagen dieselbe Kennung an verschiedenen Zeitpunkten an." disputedAct,
  demo "SPAETER-BEGRUENDETES-RECHT" "Das Pfandrecht entstand nach Aufnahme der Ausübung." laterRight,
  demo "BEGRUENDUNG-GLEICHE-ZEITMARKE" "Pfandrechtsbestellung und Ausübungsbeginn liegen an derselben Marke." equalStart,
  demo "WIDERSPRUCH-ENTSTEHUNG-FORTBESTAND" "Das Recht soll schon vor t=50 bestanden haben, obwohl es belegtermaßen erst bei t=62 begründet wurde." afterAcquisition,
  demo "FREMDER-GEGENSTAND" "Die Sicherung betrifft eine andere Seilwinde." anotherObject,
  demo "PERSOENLICHER-ANSPRUCH" "Geltend gemacht wird ein bloßer Zahlungsanspruch gegen den Eigentümer." oldContract,
  demo "RECHT-ERLOSCHEN" "Dasselbe Recht bestand am maßgeblichen Tag nicht mehr." rightEnded,
  demo "DRITTFRIST-NOCH-NICHT-VOLLENDET" "Eine konkret beurteilte Hemmung führt zur gesonderten Frist erst bei t=71." laterPeriod,
  demo "DRITTFRIST-OFFEN" "Die separate Frist zum Drittberechtigten ist noch nicht ermittelt." openPeriod,
  demo "PROVISORISCHES-FRISTDATUM" "Ein nur vorgeschlagener Endtermin bei t=71 begründet keine Aussage über Ablauf oder Fortlauf." unprovenDate,
  demo "UNGEKLAERTER-NIESSBRAUCHSERWERB" "Die eigene Fristvollendung bleibt ungeprüft." openAcquisition,
  demo "KENNUNG-AUSUEBUNG-UND-ERWERB" "Der belegte Ausübungsbeginn und die zeitlich spätere Ersitzung führen dieselbe Ereigniskennung." aliasedAcquisition]⟩

end Cases
end GermanLegalLean.BGB.UsufructPrescriptionThirdEffects
