import GermanLegalLean.Statutes.BGB.GraduatedRent
import GermanLegalLean.Statutes.BGB.MaintenanceAndModernisation

namespace GermanLegalLean.BGB.IndexedResidentialRent

open ResidentialRentAgreements (Scope RentAgreement UnilateralDemand IncreaseBasis ProtectedRentClause premise missing issue futureAgreement)
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open Deadlines (Date dateText)
open GraduatedRent (firstAfterUnchangedYear)
open MaintenanceAndModernisation (Modernisation)
open Std.Time

abbrev writingSource := "bgb.557b.1.1.indexed-rent-agreed-in-writing"
abbrev seriesSource := "bgb.557b.1.1.rent-tied-to-statutory-federal-price-index"
abbrev unchangedSource := "bgb.557b.2.1.one-year-of-unchanged-indexed-rent"
abbrev exceptionSource := "bgb.557b.2.1.sections-559-to-560-excluded-from-year-period"
abbrev constructionSource := "bgb.557b.2.2.modernisation-based-on-unattributable-construction"
abbrev heatingSource := "bgb.557b.2.2.exception-for-section-555b-number-1a"
abbrev excludesComparativeSource := "bgb.557b.2.3.comparative-rent-increase-excluded"
abbrev declarationSource := "bgb.557b.3.1.index-change-asserted-in-text-form"
abbrev movementSource := "bgb.557b.3.2.index-movement-must-be-stated"
abbrev amountSource := "bgb.557b.3.2.new-rent-or-increase-in-money"
abbrev paymentSource := "bgb.557b.3.3.payment-from-beginning-of-second-following-month"
abbrev initialSource := "bgb.557b.4.1.rent-brake-only-for-initial-index-rent"
abbrev protectionSource := "bgb.557b.5.1.adverse-index-agreement-ineffective"

structure IndexRef where
  name : String
  baseAndScale : String
  deriving BEq, Repr

inductive Rounding where
  | exactCentOnly | nearestCentHalfUp | floorCent | unknown | disputed
  deriving Repr

structure IndexAgreement where
  agreement : RentAgreement
  writing : Form.Facts
  series : IndexRef
  statutoryIndexInThisBase : Evidence := .unknown
  rentLegallyTiedToStatutoryIndex : Evidence := .unknown
  rounding : Rounding := .unknown
  deriving Repr

def IndexAgreement.written (i : IndexAgreement) (s : Scope) : Guard := .all [
  futureAgreement i.agreement .indexed .indexed s,
  .check "Die Formprüfung erfasst das gegenseitige Indexmietgeschäft" i.writing.declarations.isContract,
  Form.writtenForm i.writing]

def IndexAgreement.indexTerms (i : IndexAgreement) : Guard := .all [
  .check "Die konkrete amtliche Indexreihe und der verwendete Maßstab sind bezeichnet"
    (!i.series.name.isEmpty && !i.series.baseAndScale.isEmpty),
  premise seriesSource "Die Indexreihe ist der nach § 557b erfasste Preisindex des Statistischen Bundesamts für Deutschland"
    i.statutoryIndexInThisBase,
  premise seriesSource "Die konkret vereinbarte Miethöhe richtet sich nach dieser amtlichen Reihe"
    i.rentLegallyTiedToStatutoryIndex]

def IndexAgreement.qualifies (i : IndexAgreement) (s : Scope) : Guard := .all [i.written s,i.indexTerms]

def IndexAgreement.findings (i : IndexAgreement) (s : Scope) : List (Branch String) :=
  let subject := i.agreement.lease.subject ++ " · " ++ i.agreement.id
  let time := i.agreement.concluded.when?.bind Moment.tick?
  [issue "557b-written-index-agreement" [writingSource] subject
      "Die bezeichnete Indexmietvereinbarung wurde in Schriftform geschlossen." (i.written s) time,
   issue "557b-federal-price-index" [seriesSource] subject
      "Die vereinbarte Miethöhe richtet sich nach dem gesetzlich bezeichneten amtlichen Preisindex."
      (.all [futureAgreement i.agreement .indexed .indexed s,i.indexTerms]) time,
   issue "557b-index-agreement-under-paragraph-one" [writingSource,seriesSource] subject
      "Die Vereinbarung erfüllt die geprüften Form- und Indexvoraussetzungen des § 557b Abs. 1."
      (i.qualifies s) time]

structure IndexSample where
  series : IndexRef
  referenceMonth : Date
  published : Observation := .unknown
  value : Datum Nat := .unknown
  publishedForThisReferenceMonth : Evidence := .unknown
  deriving Repr

structure IndexComparison where
  agreementId : String
  previousRent : Datum Nat := .unknown
  old : IndexSample
  new : IndexSample
  referenceMonthsLegallyMatchThisChange : Evidence := .unknown
  baseRentAndIndexLegallyMatch : Evidence := .unknown
  deriving Repr

def IndexSample.publicationFitsReference (point : IndexSample) (asOf : Moment) : Guard := .all [
  point.published.seen asOf "Belegter Veröffentlichungszeitpunkt des verwendeten Indexstands" [movementSource],
  match point.published.when? with
  | some published => .check "Der betreffende Bezugsmonat hat bei der Veröffentlichung bereits begonnen"
      (compare point.referenceMonth published.day).isLE
  | none => missing movementSource "Veröffentlichungsmonat des verwendeten Indexstands"]

def IndexComparison.applicable (x : IndexComparison) (i : IndexAgreement) (disclosedAt : Moment) : Guard := .all [
  .check "Vertragsbasis und beide Indexfeststellungen gehören zu genau derselben Indexreihe und Skalierung"
    (x.agreementId == i.agreement.id && x.old.series == i.series && x.new.series == i.series),
  .check "Der benannte neue Bezugsmonat liegt nach dem früheren Bezugsmonat"
    ((compare x.old.referenceMonth x.new.referenceMonth).isLT),
  x.old.publicationFitsReference disclosedAt, x.new.publicationFitsReference disclosedAt,
  premise movementSource "Der ältere Indexwert gehört zum bezeichneten rechtlich geeigneten Indexmonat" x.old.publishedForThisReferenceMonth,
  premise movementSource "Der jüngere Indexwert gehört zum bezeichneten rechtlich geeigneten Indexmonat" x.new.publishedForThisReferenceMonth,
  premise movementSource "Die beiden Bezugsmonate sind für die konkrete vertragliche Indexänderung richtig gewählt"
    x.referenceMonthsLegallyMatchThisChange,
  premise amountSource "Bezeichnete Ausgangsmiete und früherer Indexwert bilden die vertraglich einschlägige Berechnungsbasis"
    x.baseRentAndIndexLegallyMatch,
  x.old.value.checked "Älterer Indexstand im vereinbarten Maßstab" [movementSource] (fun old =>
    x.new.value.checked "Jüngerer Indexstand im vereinbarten Maßstab" [movementSource] (fun new =>
      .check "Beide Indexstände sind positiv und verschieden" (0 < old && 0 < new && old != new)))]

def indexedAmount (currentRent previousIndex changedIndex : Nat) (rounding : Rounding) : Option Nat :=
  if previousIndex == 0 then none else
  let numerator := currentRent * changedIndex
  match rounding with
  | .exactCentOnly => if numerator % previousIndex == 0 then some (numerator / previousIndex) else none
  | .nearestCentHalfUp => some ((2 * numerator + previousIndex) / (2 * previousIndex))
  | .floorCent => some (numerator / previousIndex)
  | .unknown | .disputed => none

def IndexComparison.calculated (x : IndexComparison) (i : IndexAgreement) : Option Nat := do
  let before ← x.previousRent.value?
  let prior ← x.old.value.value?
  let actual ← x.new.value.value?
  indexedAmount before prior actual i.rounding

inductive IndexDisclosure where
  | twoIndexLevels (previous current : Nat)
  | signedBasisPoints (percentInHundredths : Int)
  | equivalent (legallyStatesActualIndexMovement : Evidence)
  | omitted | unknown | disputed
  deriving Repr

def IndexDisclosure.sufficient (a : IndexDisclosure) (comparison : IndexComparison) : Guard :=
  match a with
  | .twoIndexLevels earlier current =>
    comparison.old.value.checked "In der Mitteilung genannter früherer amtlicher Indexstand" [movementSource] (fun old =>
      comparison.new.value.checked "In der Mitteilung genannter neuer amtlicher Indexstand" [movementSource] (fun new =>
        .check "Die bezifferten früheren und neuen Indexstände geben die eingetretene Änderung an" (old == earlier && new == current)))
  | .signedBasisPoints disclosed =>
    comparison.old.value.checked "Früherer amtlicher Indexstand" [movementSource] (fun old =>
      comparison.new.value.checked "Neuer amtlicher Indexstand" [movementSource] (fun new =>
        .check "Der mitgeteilte Prozentsatz entspricht rechnerisch der angegebenen Indexveränderung"
          (disclosed * Int.ofNat old == (Int.ofNat new - Int.ofNat old) * 10000)))
  | .equivalent evaluated => premise movementSource "Die eingetretene Änderung ist im konkret bezeichneten Dokument rechtlich ausreichend wiedergegeben" evaluated
  | .omitted => premise movementSource "Das Dokument gibt die eingetretene Indexveränderung an" .no
  | .unknown => missing movementSource "Angabe über die eingetretene Änderung des Preisindexes"
  | .disputed => premise movementSource "Die Angabe über die Indexveränderung ist streitig" .disputed

inductive MonetaryDisclosure where
  | newRent (monthlyCents : Nat)
  | increase (monthlyCents : Nat)
  | omitted | unknown | disputed
  deriving Repr

def MonetaryDisclosure.sufficient (a : MonetaryDisclosure) (comparison : IndexComparison) (i : IndexAgreement) : Guard :=
  match a with
  | .omitted => premise amountSource "Die Miete oder Erhöhung ist im Dokument in einem Geldbetrag angegeben" .no
  | .unknown => missing amountSource "Im Dokument mitgeteilter Geldbetrag"
  | .disputed => premise amountSource "Der mitgeteilte Miet- oder Erhöhungsbetrag ist streitig" .disputed
  | .newRent cents => match comparison.calculated i with
    | some expected => .check s!"Die mitgeteilten {cents} Eurocent entsprechen der berechneten neuen Miete von {expected} Eurocent" (cents == expected)
    | none => missing amountSource "Zugeordnete Beträge und Rundung zur Prüfung der mitgeteilten Miete"
  | .increase cents => match comparison.previousRent.value?,comparison.calculated i with
    | some prior, some expected => .check "Der mitgeteilte positive Erhöhungsbetrag führt zur vorgesehenen neuen Miete"
        (cents > 0 && prior + cents == expected)
    | _, _ => missing amountSource "Zugeordnete Beträge und Rundung zur Prüfung der mitgeteilten Erhöhung"

structure RentEvent where
  agreementId : String
  id : String
  effective : Observation := .unknown
  sameRentComponentLegallyChanged : Evidence := .unknown
  route : IncreaseBasis := .unknown
  deriving Repr

def IncreaseBasis.timingException : IncreaseBasis → Guard
  | .modernisation559 | .simplified559c | .heatingModernisation559e | .operatingCosts560 =>
    premise exceptionSource "Die bereits rechtlich wirksame Änderung beruht auf §§ 559 bis 560" .yes
  | .comparativeRent558 | .other => premise exceptionSource "Die bereits rechtlich wirksame Änderung beruht auf §§ 559 bis 560" .no
  | .unknown => missing exceptionSource "Die Rechtsgrundlage der früheren Mietänderung ist belegt"
  | .disputed => premise exceptionSource "Die Rechtsgrundlage der früheren Mietänderung ist streitig" .disputed

structure RentHistory where
  agreementId : String
  indexBegins : Observation := .unknown
  openingDateIsScopeOfInitialIndexRent : Evidence := .unknown
  relevantChanges : List RentEvent := []
  /-- Vollständigkeit für den zur Jahresprüfung gewählten Stichtag. -/
  completeThroughAssessment : Evidence := .unknown
  deriving Repr

inductive AnnualReading where
  | atNewRentCommencement | alreadyAtReceipt | unknown | disputed
  deriving Repr

private def fullYear (startedAt : Observation) (candidateDay : Date) : Guard :=
  match startedAt with
  | .occurred started =>
    match firstAfterUnchangedYear started.day with
    | some day => .all [
        .atom ⟨s!"Der unveränderte Jahreszeitraum seit {dateText started.day} endet vor dem {dateText day}",.yes,.comparison,
          [unchangedSource,Deadlines.dayStartSource,Deadlines.monthsSource]⟩,
        .check s!"Die geprüfte Änderung zum {dateText candidateDay} liegt nach dem Jahreszeitraum" (compare day candidateDay).isLE]
    | none => missing unchangedSource "Kalendergrenze des unveränderten Jahreszeitraums"
  | .unknown => missing unchangedSource "Anfang des Jahreszeitraums unveränderter Miete ist belegt"
  | .disputed => premise unchangedSource "Anfang des Jahreszeitraums unveränderter Miete ist streitig" .disputed
  | .absent => premise unchangedSource "Der geprüfte Jahreszeitraum hat begonnen" .no

private def RentEvent.identified (r : RentEvent) (i : IndexAgreement) : Guard :=
  .check "Mietänderung gehört zur konkreten Indexmiete" (r.agreementId == i.agreement.id && !r.id.isEmpty)

def RentEvent.bound (r : RentEvent) (i : IndexAgreement) (s : Scope) : Guard :=
  .all [r.identified i,
    r.effective.seen s.atTime "Festgestellte frühere wirksame Mietänderung" [unchangedSource],
    premise unchangedSource "Die Änderung betrifft zeitlich wirksam genau diese Mietkomponente" r.sameRentComponentLegallyChanged]

def RentEvent.exemptUnder (r : RentEvent) (s : Scope) : Guard :=
  .all [IncreaseBasis.timingException r.route,r.route.appliesInScope s]

def RentEvent.satisfiesClock (r : RentEvent) (i : IndexAgreement) (s : Scope) (deadline : Date)
    (second : Fin 86400 := 0) : Guard :=
  let cutoff : Moment := ⟨deadline, second⟩
  let doesNotInterrupt (earlier : Guard) : Guard := .all [r.identified i,
    .any [.deny (premise unchangedSource "Die Änderung ist für diese Mietkomponente rechtswirksam" r.sameRentComponentLegallyChanged),
      r.exemptUnder s, earlier]]
  match r.effective with
  | .absent => premise unchangedSource "Die bezeichnete frühere Mietänderung ist nicht eingetreten" .yes
  | .occurred time =>
    if !time.noLaterThan cutoff then premise unchangedSource
      s!"Die Änderung am {time.display} liegt nach dem maßgeblichen Zeitpunkt am {cutoff.display}" .yes
    else if time.noLaterThan s.atTime then doesNotInterrupt (fullYear r.effective deadline)
    else doesNotInterrupt (missing unchangedSource "Wirksame Änderung für den Zeitraum bis zur Jahresprüfung")
  | .unknown | .disputed => doesNotInterrupt (fullYear r.effective deadline)

def RentHistory.yearMet (h : RentHistory) (i : IndexAgreement) (s : Scope) (deadline : Date)
    (second : Fin 86400 := 0) : Guard := .all [
  .check "Mietverlauf ist derselben Indexmiete zugeordnet" (h.agreementId == i.agreement.id),
  h.indexBegins.seen s.atTime "Anfang des geprüften Indexmietverlaufs" [unchangedSource],
  premise unchangedSource "Anfang der geprüften Zeitreihe ist der rechtlich maßgebliche Beginn der Indexmiete"
    h.openingDateIsScopeOfInitialIndexRent,
  fullYear h.indexBegins deadline,
  (if h.completeThroughAssessment == .no then
    missing unchangedSource "Vollständiger Verlauf für den maßgeblichen Jahreszeitraum"
   else premise unchangedSource "Alle bis zum maßgeblichen Zeitpunkt wirksamen und für den Jahresabstand erheblichen Änderungen sind erfasst"
    h.completeThroughAssessment),
  .all (h.relevantChanges.map (fun entry => entry.satisfiesClock i s deadline second))]

inductive AssertionParty where
  | landlord | tenant
  deriving Repr

structure ChangeNotice where
  agreementId : String
  id : String
  role : AssertionParty
  sender : String
  recipient : String
  issued : Observation := .unknown
  received : Observation := .unknown
  legallyReceivedAsThisChangeNotice : Evidence := .unknown
  indexTermsStillOperativeForThisRent : Evidence := .unknown
  assertionOfTheContractualIndexRight : Evidence := .unknown
  writing : Form.DeclarationFacts := {}
  movement : IndexDisclosure := .unknown
  amount : MonetaryDisclosure := .unknown
  deriving Repr

def ChangeNotice.matchesParties (n : ChangeNotice) (s : Scope) : Bool :=
  match n.role with
  | .landlord => n.sender == s.lease.key.landlord && n.recipient == s.lease.key.tenant
  | .tenant => n.sender == s.lease.key.tenant && n.recipient == s.lease.key.landlord

def ChangeNotice.asserted (n : ChangeNotice) (i : IndexAgreement) (s : Scope) : Guard := .all [
  i.qualifies s,
  .check "Indexänderung, Mietvereinbarung und Erklärung gegenüber der jeweils anderen Partei stimmen überein"
    (n.agreementId == i.agreement.id && !n.id.isEmpty && n.matchesParties s),
  premise declarationSource "Die Indexregelung gilt beim festgestellten Zugang für diese Mietkomponente"
    n.indexTermsStillOperativeForThisRent,
  premise declarationSource "Erklärung macht das wirtschaftlich betroffene Recht auf Mietänderung aus dieser Indexvereinbarung geltend"
    n.assertionOfTheContractualIndexRight,
  n.issued.seen s.atTime "Zugeordnete Indexmietänderung wurde als Erklärung abgegeben" [declarationSource],
  n.received.seen s.atTime "Zugang dieser Indexmietänderung bei der anderen Mietpartei" [declarationSource],
  premise declarationSource "Die konkret bezeichnete Erklärung ist rechtlich maßgeblich zugegangen"
    n.legallyReceivedAsThisChangeNotice,
  ResidentialRentAgreements.Scope.during s n.received declarationSource,
  (match n.issued,n.received with
   | .occurred issueTime,.occurred receipt => .check "Erklärungsabgabe liegt spätestens beim rechtlich zugeordneten Zugang"
       (issueTime.noLaterThan receipt)
   | _, _ => missing declarationSource "Reihenfolge der Abgabe und des Zugangs dieser Erklärung")]

def ChangeNotice.textForm (n : ChangeNotice) (i : IndexAgreement) (s : Scope) : Guard :=
  .all [n.asserted i s,Form.textForm {declarations := .single n.writing}]

def ChangeNotice.calculateFrom (n : ChangeNotice) (comparison : IndexComparison) (i : IndexAgreement) : Guard :=
  match n.issued with
  | .occurred time => comparison.applicable i time
  | .disputed => premise movementSource "Zeitpunkt der tatsächlichen Abgabe ist streitig" .disputed
  | _ => missing movementSource "Abgabezeitpunkt für die beim Erklärenden verfügbaren amtlichen Indexwerte"

def ChangeNotice.paymentDay (n : ChangeNotice) : Option Date := do
  let receipt ← n.received.when?
  let month := receipt.day.addMonthsClip (Month.Offset.ofNat 2)
  pure (Deadlines.interpretMonthTerm month.year month.month .first).lastDay

private def ChangeNotice.annualCutoff (n : ChangeNotice) (reading : AnnualReading) : Option Moment :=
  match reading with
  | .atNewRentCommencement => n.paymentDay.map (fun day => ⟨day, 0⟩)
  | .alreadyAtReceipt => n.received.when?
  | .unknown | .disputed => none

def ChangeNotice.annualTerm (n : ChangeNotice) (history : RentHistory) (i : IndexAgreement)
    (s : Scope) (reading : AnnualReading) : Guard :=
  match reading, n.annualCutoff reading with
  | .atNewRentCommencement, some start => .all [
      .assumed "Der Mindestabstand unveränderter Miete wird am Beginn der geänderten Zahlungspflicht gemessen" true [unchangedSource],
      history.yearMet i s start.day start.second]
  | .alreadyAtReceipt, some receipt => .all [
      .assumed "Die Jahresgrenze wird in dieser Lesart bereits beim Zugang des Änderungsverlangens geprüft" true [unchangedSource],
      history.yearMet i s receipt.day receipt.second]
  | .disputed, _ => premise unchangedSource "Der maßgebliche Zeitpunkt für die Wartezeit ist streitig" .disputed
  | _, _ => missing unchangedSource "Anwendung und konkreter Bezugszeitpunkt der Jahresgrenze sind bestimmt"

def ChangeNotice.effective (n : ChangeNotice) (x : IndexComparison) (history : RentHistory) (i : IndexAgreement)
    (s : Scope) (reading : AnnualReading) : Guard := .all [
  n.textForm i s,n.calculateFrom x i,n.movement.sufficient x,n.amount.sufficient x i,
  n.annualTerm history i s reading,
  (match n.paymentDay with
   | some day => s.during (.occurred ⟨day,0⟩) paymentSource
   | none => missing paymentSource "Beginn des übernächsten Monats nach Zugang ist berechenbar"),
  (match x.previousRent.value?,x.calculated i with
   | some old,some changed => .check "Die gerundete neue Miete unterscheidet sich tatsächlich von der bisherigen" (old != changed)
   | _,_ => missing amountSource "Beteiligte Beträge und Rundung sind belegt")]

def ChangeNotice.findings (n : ChangeNotice) (x : IndexComparison) (h : RentHistory) (i : IndexAgreement)
    (s : Scope) (reading : AnnualReading) : List (Branch String) :=
  let subject := i.agreement.lease.subject ++ " · " ++ n.id
  let time := n.received.when?.bind Moment.tick?
  let payment := n.paymentDay.bind (fun day => (Moment.mk day 0).tick?)
  let cutoff := n.annualCutoff reading
  let checkedChanges := h.relevantChanges.filter fun entry =>
    entry.effective.when?.all (fun time => cutoff.all time.noLaterThan)
  let amount := x.calculated i
  let description := match n.paymentDay,amount with
    | some day,some cents => s!"Die geänderte Monatsmiete von {cents} Eurocent ist mit Beginn des {dateText day} zu entrichten."
    | _,_ => "Die geänderte Miete wird zum Beginn des übernächsten Monats nach dem belegten Zugang fällig."
  [issue "557b-index-change-in-text-form" [declarationSource] subject
      "Die Änderung ist gegenüber der zugeordneten Vertragspartei in Textform geltend gemacht." (n.textForm i s) time,
    issue "557b-actual-index-movement-stated" [movementSource] subject
      "Die eingetretene Veränderung des gesetzlich einschlägigen Indexes ist in der Erklärung angegeben."
      (.all [n.asserted i s,n.calculateFrom x i,n.movement.sufficient x]) time,
    issue "557b-new-rent-or-increase-stated-in-money" [amountSource] subject
      "Der Geldbetrag der neuen Miete oder der konkreten Erhöhung ist richtig angegeben."
      (.all [n.asserted i s,n.calculateFrom x i,n.amount.sufficient x i]) time,
    issue "557b-year-of-unchanged-rent-checked" [unchangedSource] subject
      "Die Miete bleibt nach der gewählten Jahresprüfung mindestens ein Jahr unverändert."
      (.all [n.asserted i s,n.annualTerm h i s reading]) time,
    issue "557b-effect-from-second-following-month" [paymentSource] subject description
      (n.effective x h i s reading) payment] ++ checkedChanges.map (fun entry =>
    issue "557b-previous-statutory-change-does-not-reset-year" [exceptionSource] (subject ++ " · " ++ entry.id)
      "Diese wirksame frühere Änderung nach §§ 559 bis 560 bleibt bei der Jahresprüfung außer Betracht."
      (.all [n.asserted i s,entry.bound i s,entry.exemptUnder s]) (entry.effective.when?.bind Moment.tick?))

structure BuildingWork where
  demandId : String
  project : Modernisation
  completed : Observation := .unknown
  completedWorkMatchesThisDemand : Evidence := .unknown
  attributedAmountBelongsToThisWork : Evidence := .unknown
  deriving Repr

def BuildingWork.bound (w : BuildingWork) (d : UnilateralDemand) (s : Scope) : Guard := .all [
  w.project.base s.lease,
  .check "Die bauliche Maßnahme und das Erhöhungsverlangen betreffen dieselbe Sache und diese Mietparteien"
    (w.demandId == d.id && w.project.ref.project.lease == d.lease),
  w.completed.seen s.atTime "Konkret zugeordnete bauliche Maßnahme ist durchgeführt" [constructionSource],
  (match w.completed,d.made with
   | .occurred done,.occurred claimTime => .check "Durchführung liegt beim Erhöhungsverlangen bereits vor"
       (done.noLaterThan claimTime)
   | _,_ => missing constructionSource "Zeitliche Zuordnung von Durchführung und Verlangen"),
  premise constructionSource "Die festgestellte bauliche Ausführung betrifft genau dieses Verlangen" w.completedWorkMatchesThisDemand,
  premise constructionSource "Der betroffene Betrag bezieht sich auf den der Maßnahme zugeordneten Umfang"
    w.attributedAmountBelongsToThisWork]

def BuildingWork.nonAttributable (w : BuildingWork) : Guard := .all [
  .check "Der Umstand, der zur Durchführung führte, ist konkret bezeichnet" !w.project.identifiedExternalCause.isEmpty,
  premise constructionSource "Das Vorhaben wurde aufgrund dieses konkret bezeichneten Umstands durchgeführt" w.project.workDueToThisCause,
  premise constructionSource "Der Vermieter hat diesen konkreten Umstand nicht zu vertreten" w.project.causeNotAttributableToLandlord]

def BuildingWork.heatException (w : BuildingWork) (s : Scope) : Guard :=
  w.project.category s.lease .heating

structure CompetingIncrease where
  demand : UnilateralDemand
  indexAgreementId : String
  indexRentGovernsAtDemand : Evidence := .unknown
  sameRentAsIndexAgreement : Evidence := .unknown
  work : Option BuildingWork := none
  deriving Repr

def CompetingIncrease.bound (c : CompetingIncrease) (i : IndexAgreement) (s : Scope) : Guard := .all [
  i.qualifies s,c.demand.bound s,
  .check "Konkurrierendes Erhöhungsverlangen gehört zur bezeichneten Indexmiete" (c.indexAgreementId == i.agreement.id),
  premise excludesComparativeSource "Indexmietvereinbarung gilt beim konkreten Erhöhungsverlangen fort" c.indexRentGovernsAtDemand,
  premise excludesComparativeSource "Das konkurrierende Verlangen betrifft die konkret geprüfte Indexmietkomponente" c.sameRentAsIndexAgreement]

def CompetingIncrease.excludedComparative (c : CompetingIncrease) (i : IndexAgreement) (s : Scope) : Guard := .all [
  c.bound i s,
  match c.demand.statutoryRoute with
  | .unknown => missing excludesComparativeSource "Gesetzlicher Weg des konkreten Erhöhungsverlangens"
  | .disputed => premise excludesComparativeSource "Gesetzlicher Weg der Erhöhung ist streitig" .disputed
  | basis => .check "Erhöhung wird nach § 558 verlangt" (basis == .comparativeRent558)]

private def CompetingIncrease.forWork (c : CompetingIncrease) (i : IndexAgreement) (s : Scope) : Guard := .all [
  c.bound i s,c.demand.statutoryRoute.appliesInScope s,
  match c.demand.statutoryRoute with
  | .modernisation559 | .simplified559c | .heatingModernisation559e => .top
  | .unknown => missing constructionSource "Verlangen stützt sich auf einen von § 557b Abs. 2 Satz 2 erfassten Erhöhungsweg"
  | .disputed => premise constructionSource "Gesetzlicher Weg der verlangten Modernisierungserhöhung ist streitig" .disputed
  | _ => .bottom]

def CompetingIncrease.passesConstructionRestriction (c : CompetingIncrease) (i : IndexAgreement) (s : Scope) : Guard := .all [
  c.forWork i s,
  match c.work with
  | none => missing constructionSource "Beleg über die durchgeführte bauliche Maßnahme und ihren Erhöhungsbezug"
  | some w => .all [w.bound c.demand s,.any [w.nonAttributable,w.heatException s]]]

def CompetingIncrease.findings (c : CompetingIncrease) (i : IndexAgreement) (s : Scope) : List (Branch String) :=
  let subject := i.agreement.lease.subject ++ " · " ++ c.demand.id
  let time := c.demand.made.when?.bind Moment.tick?
  [issue "557b-no-comparative-rent-increase-during-index-rent" [excludesComparativeSource] subject
      "Die bezeichnete Erhöhung nach § 558 ist bei fortgeltender Indexmiete ausgeschlossen."
      (c.excludedComparative i s) time,
    issue "557b-modernisation-passes-index-specific-restriction" [constructionSource] subject
      "Die bauliche Maßnahme erfüllt für diesen Betrag die besondere Voraussetzung nach § 557b Abs. 2 Satz 2."
      (c.passesConstructionRestriction i s) time] ++
    match c.work with
    | none => []
    | some w => [issue "557b-qualifying-heating-exception" [heatingSource] subject
        "Die durchgeführte Heizungsmodernisierung nach § 555b Nr. 1a erfüllt die Ausnahme vom Erfordernis fehlenden Vertretenmüssens."
        (.all [c.forWork i s,w.bound c.demand s,w.heatException s]) time]

inductive RentState where
  | initial | laterIndexedChange | unknown | disputed
  deriving Repr

def RentState.priceBrakeFinding (state : RentState) (i : IndexAgreement) (s : Scope) : List (Branch String) :=
  let applies := match state with
    | .initial => .top
    | .laterIndexedChange => .bottom
    | .unknown => missing initialSource "Anfangsmiete oder spätere Indexänderung ist als Fragenbereich bezeichnet"
    | .disputed => premise initialSource "Einordnung als Ausgangsmiete oder spätere Indexänderung ist streitig" .disputed
  let scope := s.priceBrakeScope initialSource
  let subject := i.agreement.lease.subject ++ " · " ++ i.agreement.id
  [issue "557b-price-brake-applies-to-initial-rent" [initialSource] subject
      "Die Ausgangsmiete der Indexmiete ist im einschlägigen Wohnraumbereich nach §§ 556d bis 556g zu prüfen."
      (.all [i.qualifies s,scope,applies]) s.atTime.tick?,
    issue "557b-price-brake-does-not-apply-to-the-index-adjustment" [initialSource] subject
      "§ 557b Abs. 4 bezieht die Mietpreisgrenze auf die Ausgangsmiete. Die bezeichnete Anpassung ist eine spätere Indexänderung."
      (.all [i.qualifies s,scope,.deny applies]) s.atTime.tick?]

def protectedFinding (c : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "557b-adverse-clause-is-ineffective" [protectionSource] (c.agreement.lease.subject ++ " · " ++ c.agreement.id)
    "Die dem Mieter nachteilige Abweichung von § 557b ist unwirksam." (c.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)

private def date (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip y m d
private def event (value : Date) : Observation := .occurred ⟨value,0⟩
private def tick (value : Date) : Tick := (Moment.mk value 0).tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag I74","Wohnung W4","Derya","Emil"⟩
private def contractDay := date 2026 6 8
private def openingDay := date 2026 7 1
private def evaluation := date 2028 7 20
private def previousChangeDay := date 2027 9 1
private def horizon := tick (date 2029 5 1)
private def lease : LeaseContext := ⟨key,⟨"Grundmietvertrag",tick contractDay,.yes⟩,
  ⟨tick openingDay,none,horizon,.yes⟩,horizon,.residential,.yes,.yes,.yes⟩
private def ordinary : ResidentialLeaseScope.Review :=
  ⟨lease,tick evaluation,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def scope : Scope := ⟨ordinary,⟨evaluation,0⟩,.expresslyExcluded⟩
private def institutional : Scope := {scope with
  residential := {ordinary with lease := {lease with kind := .nonResidentialRooms}}
  institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.yes,.found openingDay⟩}
private def oldOrigin := date 2018 12 31
private def olderInstitutional : Scope := {institutional with
  residential := {institutional.residential with
    lease := {institutional.lease with formation := ⟨"Vertrag 2018",tick oldOrigin,.yes⟩}}
  institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.yes,.found oldOrigin⟩}
private def agreement : RentAgreement := ⟨key,"Indexvereinbarung I20",key.landlord,key.tenant,"Nettokaltmiete",event contractDay,.yes⟩
private def signed : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
private def series : IndexRef := ⟨"VPI Deutschland, synthetische Fallwerte","Gleiche Fallbasis und Zehntelpunkte"⟩
private def indexed : IndexAgreement := ⟨agreement,{declarations := .bilateral signed signed,samePaperDocument := .yes},
  series,.yes,.yes,.nearestCentHalfUp⟩
private def old : IndexSample := ⟨series,date 2027 6 1,event (date 2027 7 6),.found 1000,.yes⟩
private def current : IndexSample := ⟨series,date 2028 5 1,event (date 2028 6 7),.found 1100,.yes⟩
private def comparison : IndexComparison := ⟨agreement.id,.found 100000,old,current,.yes,.yes⟩
private def previousStep : RentEvent := ⟨agreement.id,"Vorige rechtlich wirksame Indexänderung",event previousChangeDay,.yes,.other⟩
private def exemptOperatingCost : RentEvent :=
  ⟨agreement.id,"Belegte zwischenzeitliche Betriebskostenänderung",event (date 2028 3 1),.yes,.operatingCosts560⟩
private def history : RentHistory := ⟨agreement.id,event openingDay,.yes,[previousStep,exemptOperatingCost],.yes⟩
private def laterStep : RentEvent := ⟨agreement.id,"Spätere Indexänderung",event (date 2028 10 1),.yes,.other⟩
private def laterHistory := {history with relevantChanges := history.relevantChanges ++ [laterStep]}
private def reviewDay := date 2028 11 5
private def retrospectiveScope : Scope := {scope with
  residential := {ordinary with atTime := tick reviewDay}
  atTime := ⟨reviewDay,0⟩}
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def notice : ChangeNotice := ⟨agreement.id,"Indexmitteilung B9",.landlord,key.landlord,key.tenant,
  event (date 2028 7 10),event (date 2028 7 12),.yes,.yes,.yes,text,.twoIndexLevels 1000 1100,.increase 10000⟩
private def lower : IndexComparison := {comparison with new := {current with value := .found 970}}
private def downwardNotice := {notice with
  role := .tenant
  sender := key.tenant
  recipient := key.landlord
  movement := .twoIndexLevels 1000 970
  amount := .newRent 97000}
private def demand : UnilateralDemand := ⟨key,"Erhöhungsverlangen M41",key.landlord,key.tenant,event (date 2028 7 13),.yes,
  .modernisation559,.yes,.no,.no⟩
private def structural : Modernisation := {
  ref := ⟨⟨key,"Neue Leitung H42"⟩,tick (date 2028 6 1)⟩
  structuralAlteration := .yes
  sustainablyReducesWaterUse := .yes
  identifiedExternalCause := "Verpflichtende Anordnung A4"
  workDueToThisCause := .yes
  causeNotAttributableToLandlord := .yes
  heating := .neither }
private def works : BuildingWork := ⟨demand.id,structural,event (date 2028 6 25),.yes,.yes⟩
private def competing : CompetingIncrease := ⟨demand,agreement.id,.yes,.yes,some works⟩
private def culpable := {works with project := {structural with causeNotAttributableToLandlord := .no}}
private def hotWater := {culpable with project := {culpable.project with heating := .placed .yes}}
private def specialHeatDemand := {competing with
  demand := {demand with statutoryRoute := .heatingModernisation559e}
  work := some hotWater}
private def clause : ProtectedRentClause := ⟨{agreement with id := "Nachteilig gekürzte Wartezeit"},.yes⟩
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

theorem actual_price_change_is_computed_from_matching_series_and_the_notice_uses_that_amount :
    (indexed.qualifies scope).established &&
    (comparison.calculated indexed == some 110000) &&
    (notice.effective comparison history indexed scope .atNewRentCommencement).established &&
    ({notice with movement := .signedBasisPoints 1000}.effective comparison history indexed scope .atNewRentCommencement).established &&
    ({notice with amount := .increase 11000}.effective comparison history indexed scope .atNewRentCommencement).established false &&
    ({notice with movement := .omitted}.effective comparison history indexed scope .atNewRentCommencement).established false &&
    (notice.effective {comparison with new := {current with series := {series with baseAndScale := "Andere Basis"}}}
      history indexed scope .atNewRentCommencement).established false &&
    (indexedAmount 101 100 101 .nearestCentHalfUp == some 102) &&
    (indexedAmount 101 100 101 .exactCentOnly == none) := by decide

theorem text_form_publication_and_declaring_party_are_distinct :
    (downwardNotice.effective lower history indexed scope .atNewRentCommencement).established &&
    (lower.calculated indexed == some 97000) &&
    ({notice with writing := {text with declarationOnMedium := .no}}.effective comparison history indexed scope .atNewRentCommencement).established false &&
    ({notice with sender := key.tenant}.effective comparison history indexed scope .atNewRentCommencement).established false &&
    undecided ({notice with received := .unknown}.effective comparison history indexed scope .atNewRentCommencement) &&
    (notice.effective {comparison with new := {current with published := event (date 2028 7 11)}} history
      indexed scope .atNewRentCommencement).established false := by decide

theorem next_rent_starts_two_months_after_receipt_and_timing_readings_can_diverge :
    (notice.paymentDay.map dateText == some "2028-09-01") &&
    (({notice with received := event (date 2028 12 31)}.paymentDay).map dateText == some "2029-02-01") &&
    (notice.annualTerm history indexed scope .atNewRentCommencement).established &&
    (notice.annualTerm history indexed scope .alreadyAtReceipt).established false &&
    ({notice with received := event (date 2028 6 30)}.annualTerm history indexed scope .atNewRentCommencement).established false &&
    (notice.annualTerm {history with relevantChanges := [previousStep,{exemptOperatingCost with route := .other}]}
      indexed scope .atNewRentCommencement).established false &&
    undecided (notice.annualTerm {history with completeThroughAssessment := .unknown} indexed scope .atNewRentCommencement) := by decide

theorem later_changes_and_irrelevant_unknowns_do_not_defeat_the_earlier_index_change :
    let potentiallyRelevant := {exemptOperatingCost with effective := .unknown, route := .other}
    let anotherComponent := {potentiallyRelevant with sameRentComponentLegallyChanged := .no}
    let uncertain := {history with relevantChanges := history.relevantChanges ++ [potentiallyRelevant]}
    let irrelevant := {history with relevantChanges := history.relevantChanges ++ [anotherComponent]}
    let sameDayLater : RentEvent := {laterStep with effective := .occurred ⟨date 2028 9 1, 1⟩}
    (notice.effective comparison laterHistory indexed retrospectiveScope .atNewRentCommencement).established &&
    undecided (notice.annualTerm uncertain indexed retrospectiveScope .atNewRentCommencement) &&
    (notice.annualTerm irrelevant indexed retrospectiveScope .atNewRentCommencement).established &&
    (sameDayLater.satisfiesClock indexed retrospectiveScope (date 2028 9 1)).established &&
    (sameDayLater.satisfiesClock indexed retrospectiveScope (date 2028 9 1) 1).established false := by decide

theorem modernisation_requires_a_prescribed_construction_ground_or_a_qualifying_heater :
    (competing.passesConstructionRestriction indexed scope).established &&
    ({competing with work := some culpable}.passesConstructionRestriction indexed scope).established false &&
    ({competing with work := some hotWater}.passesConstructionRestriction indexed scope).established &&
    (specialHeatDemand.passesConstructionRestriction indexed scope).established &&
    undecided ({competing with work := none}.passesConstructionRestriction indexed scope) &&
    ({competing with demand := {demand with statutoryRoute := .comparativeRent558}}.excludedComparative indexed scope).established := by decide

private def supports (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun row => row.id == id && row.supported)

theorem initial_brake_scope_and_protection_are_checked_for_their_own_question :
    supports (RentState.initial.priceBrakeFinding indexed scope) "557b-price-brake-applies-to-initial-rent" &&
    !(supports (RentState.laterIndexedChange.priceBrakeFinding indexed scope) "557b-price-brake-applies-to-initial-rent") &&
    supports (RentState.laterIndexedChange.priceBrakeFinding indexed scope) "557b-price-brake-does-not-apply-to-the-index-adjustment" &&
    (clause.ineffectiveUnder scope protectionSource).established &&
    ({clause with harmsTenantByDepartingFromThisProvision := .no}.ineffectiveUnder scope protectionSource).established false := by decide

theorem institutional_extension_has_its_own_time_and_statutory_route_boundary :
    (indexed.qualifies institutional).established && (indexed.qualifies olderInstitutional).established false &&
    (clause.ineffectiveUnder olderInstitutional protectionSource).established false &&
    (competing.passesConstructionRestriction indexed institutional).established &&
    (specialHeatDemand.passesConstructionRestriction indexed institutional).established false &&
    (exemptOperatingCost.exemptUnder institutional).established false := by decide

private def sample (id description : String) (findings : List (Branch String)) (asOf := evaluation) : PackageCase :=
  {id,description,asOf := some (tick asOf),findings,
   issues := ["Indexpunkte und Geldbeträge sind fiktive Fallwerte. Die Monatsmiete wird proportional mit der ausgewiesenen Rundung berechnet.",
     "Geprüft sind besondere Anforderungen der Indexmiete. Weitere Voraussetzungen der Mieterhöhung, der Mietpreisgrenze und der Wirksamkeit einzelner Klauseln bleiben eigenständig."]}

def cases : List PackageCase := [
  sample "RIX-557B-SCHRIFTFORM-AMTLICHE-REIHE" "Beide Parteien haben die einheitliche Urkunde mit der zutreffend bezeichneten amtlichen Indexreihe unterschrieben."
    (indexed.findings scope),
  sample "RIX-557B-ERHOEHUNG" "Der Mietzins folgt dem fiktiven Anstieg von 1000 auf 1100 Indexpunkte im selben Maßstab."
    (notice.findings comparison history indexed scope .atNewRentCommencement),
  sample "RIX-557B-SENKUNG" "Der Mieter macht die bei gesunkenem Index nach derselben Ausgangsmiete berechnete Mietsenkung geltend."
    (downwardNotice.findings lower history indexed scope .atNewRentCommencement),
  sample "RIX-557B-FALSCHER-GELDBETRAG" "Das Schreiben beziffert die Erhöhung mit 110 Euro. Der gesetzlich eingeordnete Indexanstieg ergibt 100 Euro."
    ({notice with amount := .increase 11000}.findings comparison history indexed scope .atNewRentCommencement),
  sample "RIX-557B-TEXTFORM-FEHLT" "Der Träger der Erklärung erfüllt die Voraussetzung der Textform nicht."
    ({notice with writing := {text with declarationOnMedium := .no}}.findings comparison history indexed scope .atNewRentCommencement),
  sample "RIX-557B-ZUGANG-OFFEN" "Der maßgebliche Zugang der bezeichneten Erklärung ist unbekannt."
    ({notice with received := .unknown}.findings comparison history indexed scope .atNewRentCommencement),
  sample "RIX-557B-AUSLEGUNG-ZUGANG" "Im ausdrücklich gewählten Vergleichsprofil ist der Jahresabstand schon beim Zugang des Schreibens zu prüfen."
    (notice.findings comparison history indexed scope .alreadyAtReceipt),
  sample "RIX-557B-KEINE-JAHRESAUSNAHME" "Eine zwischenzeitliche Mietänderung gehört unter den Fallprämissen nicht zu §§ 559 bis 560. Die Jahresfrist läuft von dieser Erhöhung neu."
    (notice.findings comparison {history with relevantChanges := [previousStep,{exemptOperatingCost with route := .other}]}
      indexed scope .atNewRentCommencement),
  sample "RIX-557B-MIETVERLAUF-OFFEN" "Ob weitere relevante Mietänderungen vorliegen, bleibt offen."
    (notice.findings comparison {history with completeThroughAssessment := .unknown} indexed scope .atNewRentCommencement),
  sample "RIX-557B-SPAETERE-AENDERUNG" "Die nächste Indexänderung ist im Rückblick belegt. Sie liegt nach dem für die frühere Mitteilung maßgeblichen Jahresstichtag."
    (notice.findings comparison laterHistory indexed retrospectiveScope .atNewRentCommencement) reviewDay,
  sample "RIX-557B-NICHT-ZU-VERTRETEN" "Für die durchgeführte bauliche Modernisierung liegen nicht zu vertretende Umstände vor."
    (competing.findings indexed scope),
  sample "RIX-557B-ZU-VERTRETEN" "Der Vermieter hat den Anlass der allgemeinen baulichen Veränderung zu vertreten. Ein Heizungsfall ist widerlegt."
    ({competing with work := some culpable}.findings indexed scope),
  sample "RIX-557B-HEIZUNG-RUECKAUSNAHME" "Die eingebaute Anlage ist nach § 555b Nr. 1a eingeordnet. Der Vermieter hat den Anlass zu vertreten."
    ({competing with work := some hotWater}.findings indexed scope),
  sample "RIX-557B-VERGLEICHSMIETE-AUSGESCHLOSSEN" "Während der Indexmiete verlangt der Vermieter die Erhöhung nach § 558."
    ({competing with demand := {demand with statutoryRoute := .comparativeRent558}}.findings indexed scope),
  sample "RIX-557B-PREISGRENZE-AUSGANGSMIETE" "Geprüft wird die Ausgangsmiete der Indexmietvereinbarung."
    (RentState.initial.priceBrakeFinding indexed scope),
  sample "RIX-557B-KEINE-PREISGRENZE-FUER-ANPASSUNG" "Geprüft wird eine spätere reine Indexanpassung."
    (RentState.laterIndexedChange.priceBrakeFinding indexed scope),
  sample "RIX-557B-INSTITUTION-VOR-STICHTAG" "Das vom Träger geschlossene Mietverhältnis entstand rechtlich am 31. Dezember 2018."
    (indexed.findings olderInstitutional ++ [protectedFinding clause olderInstitutional]),
  sample "RIX-557B-INSTITUTION-EIGENER-ERHOEHUNGSWEG" "Die qualifizierte Anmietung entstand nach dem Stichtag. Gegenstand ist eine Erhöhung nach dem eigenen Weg des § 559e."
    (indexed.findings institutional ++ specialHeatDemand.findings indexed institutional),
  sample "RIX-557B-NACHTEILIGE-KLAUSEL" "Die vereinbarte Abweichung von § 557b verkürzt die Mindestdauer zum Nachteil des Mieters."
    [protectedFinding clause scope]]

end Examples

def package : Package where
  id := "indexed-residential-rent"
  title := "Indexmiete, Erklärung und gesetzliche Erhöhungswege (§ 557b BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.IndexedResidentialRent
