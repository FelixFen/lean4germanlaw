import GermanLegalLean.Statutes.BGB.HandwrittenTestament

namespace GermanLegalLean.BGB.OrdinaryTestamentForms

open InheritanceAcceptance (Observed)
open TestamentaryCapacity (Assessment)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)

abbrev publicSource := "bgb.2231.1.notarial-record-is-an-ordinary-testamentary-form"
abbrev privateSource := "bgb.2231.2.holographic-testament-is-an-ordinary-form"
abbrev directSource := "bgb.2232.1.direct-declaration-of-last-will-to-notary"
abbrev deliverySource := "bgb.2232.1.personal-delivery-of-a-writing-with-last-will-declaration"
abbrev sealSource := "bgb.2232.2.delivered-writing-may-be-open-or-closed"
abbrev writerSource := "bgb.2232.2.delivered-writing-need-not-be-written-by-testator"
abbrev minorSource := "bgb.2233.1.1.minor-can-declare-directly-or-deliver-open-writing"
abbrev readingSource := "bgb.2233.2.1.nonreader-can-only-declare-directly-to-notary"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (sources : List String) (g : Guard) (t : Option Tick) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then t else none⟩

inductive NotarialSignature where
  | signedRecord (ownSignatureOfThisNotary : Evidence)
  | signedEnvelope (sealedEnvelopeIsForThisRecord : Evidence) (thisNotarySignedTheInscription : Evidence)
  | absentAfterReview | unknown | disputed
  deriving Repr

def NotarialSignature.suffices : NotarialSignature → Guard
  | .signedRecord proved => fact publicSource "Der beurkundende Notar hat die einschlägige Niederschrift eigenhändig unterschrieben (§ 13 Abs. 3 BeurkG)" proved
  | .signedEnvelope sealed signed => .all [
      fact publicSource "Der verschlossene Umschlag enthält genau diese Niederschrift über die Verfügung (§ 35 BeurkG)" sealed,
      fact publicSource "Der beurkundende Notar hat die Aufschrift dieses verschlossenen Umschlags unterschrieben (§ 35 BeurkG)" signed]
  | .absentAfterReview => .bottom
  | .unknown => gap publicSource "Die erforderliche Unterschrift des Notars zur Niederschrift oder an ihrem verschlossenen Umschlag ist festgestellt"
  | .disputed => fact publicSource "Unterschrift des Notars für die Niederschrift oder ihren Umschlag ist streitig" .disputed

inductive RecordMedium where
  | paper
  | electronic (procedureLegallySufficesInThisCase : Evidence)
  | unknown | disputed
  deriving Repr

def RecordMedium.acceptable : RecordMedium → Guard
  | .paper => .top
  | .electronic reviewed => fact publicSource "Wirksamkeit dieser elektronischen Niederschrift trotz der Sollvorschrift des § 31 BeurkG ist rechtlich geprüft" reviewed
  | .unknown => gap publicSource "Das Medium der Niederschrift und die verfahrensrechtlichen Voraussetzungen sind bestimmt"
  | .disputed => fact publicSource "Das nach dem Beurkundungsrecht maßgebliche Medium ist streitig" .disputed

structure NotarialRecord where
  testament : String
  testator : String
  notary : String
  record : String
  hearingAt : Tick
  legallyAuthorizedNotaryForThisAct : Evidence := .unknown
  notarizedProceedingRecorded : Evidence := .unknown
  containsTheRequiredDeclarationsAndParticipants : Evidence := .unknown
  readingOrLegalSubstituteAndApprovalOfMinutes : Evidence := .unknown
  participantsSignatureOrLawfulReplacement : Evidence := .unknown
  signature : NotarialSignature := .unknown
  medium : RecordMedium := .unknown
  applicableFurtherProcedureRequirements : Evidence := .unknown
  deriving Repr

def NotarialRecord.bound (n : NotarialRecord) (w : Will) : Guard := .all [w.guard [publicSource],
  .check "Niederschrift, Testament, Testierender und beurkundender Notar sind eindeutig aufeinander bezogen"
    (n.testament == w.id && n.testator == w.testator && !n.notary.isEmpty && !n.record.isEmpty &&
      n.notary != w.testator && n.hearingAt ≤ w.review.asOf),
  match w.executed.time with
  | some t => .check "Die Niederschrift betrifft die Verhandlung, in der genau diese Verfügung errichtet wurde" (n.hearingAt == t)
  | none => gap publicSource "Verhandlung und Errichtung sind zeitlich einander zugeordnet"]

def NotarialRecord.procedure (n : NotarialRecord) (w : Will) : Guard := .all [n.bound w,
  fact publicSource "Gerade dieser Notar ist zur Beurkundung der bezeichneten Erklärung rechtlich befugt"
    n.legallyAuthorizedNotaryForThisAct,
  fact publicSource "Über die konkrete Verhandlung wurde nach § 8 BeurkG eine Niederschrift aufgenommen"
    n.notarizedProceedingRecorded,
  fact publicSource "Die erforderlichen Bezeichnungen und die abgegebene Erklärung sind in der Niederschrift enthalten (§ 9 BeurkG)"
    n.containsTheRequiredDeclarationsAndParticipants,
  fact publicSource "Die Niederschrift wurde in rechtlich ausreichender Weise vorgetragen und genehmigt (§ 13 BeurkG)"
    n.readingOrLegalSubstituteAndApprovalOfMinutes,
  fact publicSource "Unterschrift des Beteiligten oder rechtlich zulässiges Ersatzverfahren ist für die Niederschrift belegt"
    n.participantsSignatureOrLawfulReplacement,
  n.signature.suffices,n.medium.acceptable,
  fact publicSource "Weitere einschlägige Anforderungen an Notar, Beteiligte und Beurkundungsverfahren sind rechtlich geprüft"
    n.applicableFurtherProcedureRequirements]

inductive DirectChannel where
  | spoken
  | otherLegallySufficient (communicationIsLegallySuitable : Evidence)
  | unknown | disputed
  deriving Repr

def DirectChannel.sufficient : DirectChannel → Guard
  | .spoken => .top
  | .otherLegallySufficient e => fact directSource "Andere persönliche Verständigungsweise ist nach dem einschlägigen Beurkundungsrecht für diese Erklärung zulässig" e
  | .unknown => gap directSource "Rechtlich maßgebliche Verständigungsweise gegenüber dem Notar ist geprüft"
  | .disputed => fact directSource "Verständigung über den letzten Willen ist streitig" .disputed

inductive Presentation where
  | openWriting | closedWriting | unknown | disputed
  deriving Repr

def Presentation.openAtDelivery : Presentation → Guard
  | .openWriting => .top
  | .closedWriting => .bottom
  | .unknown => gap sealSource "Ob die Schrift bei der konkreten Übergabe offen ist, ist festgestellt"
  | .disputed => fact sealSource "Zustand der Schrift bei der konkreten Übergabe ist streitig" .disputed

def Presentation.closedAtDelivery : Presentation → Guard
  | .openWriting => .bottom
  | .closedWriting => .top
  | .unknown => gap sealSource "Ob die Schrift bei der konkreten Übergabe verschlossen ist, ist festgestellt"
  | .disputed => fact sealSource "Verschluss der Schrift bei der konkreten Übergabe ist streitig" .disputed

inductive Writer where
  | testator | anotherPerson (author : String) | unknown | disputed
  deriving Repr

def Writer.draftedByAnother (w : Writer) (testator : String) : Guard :=
  match w with
  | .testator => .bottom
  | .anotherPerson author => .check "Die Schrift wurde nachweislich von einer anderen Person als dem Erblasser verfertigt"
      (!author.isEmpty && author != testator)
  | .unknown => gap writerSource "Eine andere verfassende Person ist konkret festgestellt"
  | .disputed => fact writerSource "Verfasserschaft der übergebenen Schrift ist streitig" .disputed

structure DeliveredWriting where
  testament : String
  sheet : String
  sender : String
  recipient : String
  delivery : Observed
  presentation : Presentation
  writer : Writer := .unknown
  accompaniesDeclarationThatWritingContainsLastWill : Evidence := .unknown
  notedInThisRecord : String := ""
  recordEstablishesActualHandover : Evidence := .unknown
  deriving Repr

def DeliveredWriting.actualHandover (d : DeliveredWriting) (n : NotarialRecord) (w : Will) : Guard := .all [
  .check "Übergebende Person, bestimmte Schrift, Verfügungsinhalt und beurkundender Notar sind verbunden"
    (d.testament == w.id && d.sender == w.testator && d.recipient == n.notary && !d.sheet.isEmpty),
  d.delivery.byTime "Der Erblasser hat dem Notar genau diese Schrift tatsächlich übergeben" n.hearingAt [deliverySource]]

def DeliveredWriting.qualified (d : DeliveredWriting) (n : NotarialRecord) (w : Will) : Guard := .all [
  d.actualHandover n w,
  fact deliverySource "Die Übergabe erfolgte mit der Erklärung, dass die Schrift den letzten Willen des Erblassers enthalte"
    d.accompaniesDeclarationThatWritingContainsLastWill,
  .check "Feststellung der Übergabe steht in der Niederschrift über genau diese Verfügung"
    (d.notedInThisRecord == n.record && !d.notedInThisRecord.isEmpty),
  fact deliverySource "In der Niederschrift ist die Übergabe dieser Schrift festgestellt (§ 30 Satz 1 BeurkG)"
    d.recordEstablishesActualHandover]

inductive Mode where
  | direct (channel : DirectChannel) (declaredToThisNotaryByTestator : Evidence)
  | delivered (document : DeliveredWriting)
  | unknown | disputed
  deriving Repr

structure ReadingAssessment where
  testament : String
  testator : String
  notary : String
  hearingAt : Tick
  reportsBeingUnableToRead : Evidence := .unknown
  notaryConvincedOfInabilityToRead : Evidence := .unknown
  deriving Repr

def ReadingAssessment.bound (r : ReadingAssessment) (n : NotarialRecord) : Guard :=
  if r.testament != n.testament || r.testator != n.testator || r.notary != n.notary || r.hearingAt != n.hearingAt then
    gap readingSource "Der Lesebefund betrifft diese Person und dieselbe notarielle Errichtung"
  else .top

def ReadingAssessment.onlyDirect (r : ReadingAssessment) (n : NotarialRecord) : Guard :=
  .all [r.bound n,.any [
    fact readingSource "Der Erblasser gibt an, Geschriebenes nicht lesen zu können" r.reportsBeingUnableToRead,
    fact readingSource "Der Notar ist von der Unfähigkeit überzeugt, Geschriebenes zu lesen" r.notaryConvincedOfInabilityToRead]]

def ReadingAssessment.handoverNotBarred (r : ReadingAssessment) (n : NotarialRecord) : Guard :=
  .all [r.bound n,.deny (r.onlyDirect n)]

structure NotarialAttempt where
  record : NotarialRecord
  mode : Mode
  reading : ReadingAssessment
  deriving Repr

def NotarialAttempt.directlyDeclared (n : NotarialAttempt) (f : Facts) : Guard := .all [f.personal,n.record.procedure f.will,
  match n.mode with
  | .direct channel declared => .all [channel.sufficient,
      fact directSource "Der Erblasser hat genau diesem Notar seinen letzten Willen unmittelbar erklärt" declared]
  | .delivered _ => .bottom
  | .unknown => gap directSource "Persönliche Erklärung des Erblassers gerade zu diesem Notar ist geprüft"
  | .disputed => fact directSource "Persönliche Erklärung des letzten Willens gegenüber dem Notar ist streitig" .disputed]

def NotarialAttempt.delivered (n : NotarialAttempt) (f : Facts) : Guard := .all [f.personal,n.record.procedure f.will,
  match n.mode with
  | .delivered d => d.qualified n.record f.will
  | .direct _ _ => .bottom
  | .unknown => gap deliverySource "Übergabe der Schrift nebst Erklärung über den letzten Willen ist festgestellt"
  | .disputed => fact deliverySource "Übergabe der Schrift nebst Erklärung über den letzten Willen ist streitig" .disputed]

def NotarialAttempt.recordedHandover (n : NotarialAttempt) (f : Facts) : Guard := .all [n.record.bound f.will,
  match n.mode with
  | .delivered d => d.actualHandover n.record f.will
  | .direct _ _ => .bottom
  | .unknown => gap deliverySource "Ob eine konkrete Schrift bei dieser Errichtung übergeben wurde, ist geklärt"
  | .disputed => fact deliverySource "Tatsächliche Übergabe der konkret bezeichneten Schrift ist streitig" .disputed]

def NotarialAttempt.openWriting (n : NotarialAttempt) : Guard :=
  match n.mode with
  | .delivered d => d.presentation.openAtDelivery
  | .direct _ _ => .bottom
  | .unknown => gap sealSource "Weg der Errichtung und bei Übergabe der Zustand der Schrift sind festgestellt"
  | .disputed => fact sealSource "Weg der Errichtung und Zustand der übergebenen Schrift sind streitig" .disputed

def NotarialAttempt.sealedWriting (n : NotarialAttempt) : Guard :=
  match n.mode with
  | .delivered d => d.presentation.closedAtDelivery
  | .direct _ _ => .bottom
  | .unknown => gap sealSource "Weg der Errichtung und bei Übergabe der Zustand der Schrift sind festgestellt"
  | .disputed => fact sealSource "Weg der Errichtung und Zustand der übergebenen Schrift sind streitig" .disputed

def NotarialAttempt.thirdPartyText (n : NotarialAttempt) (f : Facts) : Guard :=
  match n.mode with
  | .delivered d => d.writer.draftedByAnother f.will.testator
  | .direct _ _ => .bottom
  | .unknown => gap writerSource "Eine übergebene und von einer anderen Person geschriebene Schrift ist belegt"
  | .disputed => fact writerSource "Eine von einer anderen Person geschriebene Schrift ist streitig" .disputed

def NotarialAttempt.deliveryAllowed (n : NotarialAttempt) (f : Facts) (age : Assessment)
    (adultAgeCompatible : Guard := .top) : Guard :=
  let adult := if adultAgeCompatible.established then
    .all [age.bound f.will minorSource,.deny (age.isMinor f.will)] else adultAgeCompatible
  .all [n.delivered f,n.reading.handoverNotBarred n.record,.any [n.openWriting,adult]]

def NotarialAttempt.ordinary (n : NotarialAttempt) (f : Facts) (age : Assessment)
    (adultAgeCompatible : Guard := .top) : Guard :=
  .any [n.directlyDeclared f,n.deliveryAllowed f age adultAgeCompatible]

def NotarialAttempt.minorUsesAllowedMethod (n : NotarialAttempt) (f : Facts) (age : Assessment)
    (minorAgeCompatible : Guard := .top) : Guard := .all [
  (if minorAgeCompatible.established then age.isMinor f.will else minorAgeCompatible),
  .any [n.directlyDeclared f,.all [n.deliveryAllowed f age,n.openWriting]]]

def NotarialAttempt.nonReaderUsesAllowedMethod (n : NotarialAttempt) (f : Facts) : Guard := .all [
  n.reading.onlyDirect n.record,n.directlyDeclared f]

structure Review where
  declaration : Facts
  capacity : Assessment
  notarial : Option NotarialAttempt := none
  holographic : Option HandwrittenTestament.Review := none
  deriving Repr

private def Review.matchesHolographic (r : Review) (h : HandwrittenTestament.Review) : Bool :=
  let w := r.declaration.will
  h.will.id == w.id && h.will.testator == w.testator && h.will.review.caseId == w.review.caseId &&
    h.will.executed.time == w.executed.time && h.capacity.atExecution == r.capacity.atExecution

private def Review.linkedCapacityRecord (r : Review) : Option Assessment :=
  let w := r.declaration.will
  r.holographic.bind fun h =>
    if r.matchesHolographic h && (h.capacity.bound h.will privateSource).established &&
        (r.capacity.bound w privateSource).established then some h.capacity else none

def Review.ageCompatibleAt (r : Review) (minimum : Nat) (source : String) : Guard :=
  match r.capacity.completedAge,(r.linkedCapacityRecord.bind (·.completedAge)) with
  | some a,some b =>
    if decide (minimum ≤ a) != decide (minimum ≤ b) then
      fact source s!"Altersbelege derselben Errichtung widersprechen einander an der rechtlichen Grenze von {minimum} Jahren" .disputed
    else .top
  | _,_ => .top

def Review.capacityCompatible (r : Review) : Guard :=
  let w := r.declaration.will
  let source := TestamentaryCapacity.impairmentSource
  let primary := r.capacity.cognition.withoutRequiredAbility
  let mental := match r.linkedCapacityRecord with
    | some independent =>
      let other := independent.cognition.withoutRequiredAbility
      if (primary.established && other.established false) || (primary.established false && other.established) then
        fact source "Zwei Befunde zur Testierfähigkeit derselben Person bei derselben Errichtung widersprechen einander" .disputed
      else .deny primary
    | none => .deny primary
  let minimum := r.ageCompatibleAt 16 TestamentaryCapacity.minimumAgeSource
  .all [r.capacity.bound w source,
    (if minimum.established then r.capacity.ageAllows w else minimum),mental]

def Review.publicForm (r : Review) : Guard :=
  match r.notarial with
  | some n => n.ordinary r.declaration r.capacity (r.ageCompatibleAt 18 minorSource)
  | none => gap publicSource "Eine Errichtung zur Niederschrift eines Notars ist festgestellt"

def Review.privateForm (r : Review) : Guard :=
  let w := r.declaration.will
  match r.holographic with
  | some h =>
    let authorship := match r.notarial.map (·.mode) with
      | some (.delivered d) =>
        if d.sheet == w.id && d.testament == w.id && d.sender == w.testator &&
            h.wholeDeclarationWrittenByTestatorByHand == .yes && (d.writer.draftedByAnother w.testator).established then
          fact privateSource "Für dieselbe Erklärung liegen widersprüchliche Belege zur eigenhändigen Niederschrift vor" .disputed
        else .top
      | _ => .top
    .all [r.declaration.personal,r.capacity.bound w privateSource,authorship,
      .check "Eigenhändige und allgemeine Errichtungsakte betreffen dieselbe Person, Verfügung und Zeit"
        (r.matchesHolographic h),
      (match h.capacity.completedAge,r.capacity.completedAge with
       | some a,some b =>
         if a == b then .top else fact privateSource "Für dieselbe Errichtung sind unterschiedliche Altersbefunde belegt" .disputed
       | _,_ => gap privateSource "Altersbefunde sind der konkreten eigenhändigen Errichtung zugeordnet"),
      h.formSatisfied]
  | none => gap privateSource "Eine eigenhändige Errichtung nach § 2247 ist festgestellt"

def Review.capacityAndOrdinaryForm (r : Review) : Guard := .all [
  r.capacityCompatible,.any [r.publicForm,r.privateForm]]

def Review.findings (r : Review) : List (Branch String) :=
  let f := r.declaration
  let w := f.will
  let time := w.executed.time
  [emit "2231-valid-ordinary-form-by-notarial-record" w.id
      "Die konkret geprüfte ordentliche Form zur Niederschrift des Notars ist erfüllt."
      [publicSource] r.publicForm time,
   emit "2231-valid-ordinary-form-by-holographic-declaration" w.id
      "Die konkret geprüfte ordentliche Form durch eigenhändige Erklärung nach § 2247 ist erfüllt."
      [privateSource] r.privateForm time,
   emit "2231-ordinary-testamentary-form-and-capacity-are-shown-for-this-act" w.id
      "Für die konkrete Erklärung sind die Testierfähigkeit und mindestens einer der beiden ordentlichen Formwege belegt."
      [publicSource,privateSource] r.capacityAndOrdinaryForm time] ++
  r.notarial.toList.flatMap fun n =>
    let delivery := n.deliveryAllowed f r.capacity (r.ageCompatibleAt 18 minorSource)
    let handedOver := n.recordedHandover f
    [emit "2232-last-will-is-declared-directly-to-the-notary" w.id
        "Die persönliche unmittelbare Erklärung des letzten Willens gegenüber dem Notar erfüllt diesen öffentlichen Errichtungsweg."
        [directSource] (n.directlyDeclared f) time,
     emit "2232-last-will-adopted-by-personal-delivery-of-the-writing" w.id
        "Persönliche Übergabe der Schrift mit der zugehörigen Erklärung und nachgewiesene Niederschrift erfüllen den geprüften Formweg."
        [deliverySource] delivery time,
     emit "2232-open-writing-actually-delivered" w.id
        "Die im konkreten Errichtungsfall übergebene Schrift war offen."
        [sealSource] (.all [handedOver,n.openWriting]) time,
     emit "2232-sealed-writing-actually-delivered" w.id
        "Die im konkreten Errichtungsfall übergebene Schrift war verschlossen."
        [sealSource] (.all [handedOver,n.sealedWriting]) time,
     emit "2232-writing-by-another-person-is-not-a-bar-under-the-tested-public-route" w.id
        "Die nachgewiesene Verfasserschaft einer anderen Person hindert die Errichtung durch diese zulässige Übergabe nicht."
        [writerSource] (.all [delivery,n.thirdPartyText f]) time,
     emit "2233-minor-uses-direct-declaration-or-open-writing" w.id
        "Der Minderjährige nutzt einen der ihm eröffneten notariellen Errichtungswege."
        [minorSource] (n.minorUsesAllowedMethod f r.capacity (r.ageCompatibleAt 18 minorSource)) time,
     emit "2233-the-mapped-reading-inability-restricts-the-testator-to-direct-declaration" w.id
        "Für die festgestellte Lesebeschränkung kommt nur die unmittelbare Erklärung gegenüber dem Notar in Betracht."
        [readingSource] (.all [n.record.bound w,n.reading.onlyDirect n.record]) time,
     emit "2233-nonreader-performs-the-permitted-direct-declaration" w.id
        "Die bei Lesebeschränkung zulässige unmittelbare Erklärung ist konkret belegt."
        [readingSource] (n.nonReaderUsesAllowedMethod f) time]

namespace Examples

private def w : Will := ⟨⟨"Testamentsakte N61","Errichtung am bezeichneten Tag",840,.yes⟩,
  "Verfügung V71","Aida Kremper",Observed.at 520⟩
private def declaration : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def capacityAt (age : Nat) : Assessment := ⟨w.id,w.testator,520,some age,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def record : NotarialRecord := ⟨w.id,w.testator,"Notarin Leda Schoor","Niederschrift N31",520,.yes,.yes,.yes,.yes,.yes,
  .signedRecord .yes,.paper,.yes⟩
private def reader : ReadingAssessment := ⟨w.id,w.testator,record.notary,520,.no,.no⟩
private def pronounced : NotarialAttempt := ⟨record,.direct .spoken .yes,reader⟩
private def delivered (state : Presentation) (writer : Writer := .anotherPerson "Beatrix Holt")
    (actualSheet : String := "Gesondertes Schriftstück G61") : NotarialAttempt :=
  let sheet : DeliveredWriting := ⟨w.id,actualSheet,w.testator,record.notary,Observed.at 520,state,
    writer,.yes,record.record,.yes⟩
  ⟨record,.delivered sheet,reader⟩
private def closed := delivered .closedWriting
private def openWritingCase := delivered .openWriting
private def nonReader (p : NotarialAttempt) : NotarialAttempt := {p with reading.notaryConvincedOfInabilityToRead := .yes}
private def ordinary (n : NotarialAttempt) (age : Nat := 42) : Review := ⟨declaration,capacityAt age,some n,none⟩
private def h : HandwrittenTestament.Review := ⟨declaration,capacityAt 42,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.omitted,.no,.unknown,.unknown⟩,⟨.complete "Birkendorf",.unknown,.unknown,.unknown⟩⟩
private def both : Review := {ordinary (delivered .openWriting .testator w.id) with holographic := some h}
private def alternativeUnsealed := {pronounced with record.signature := .signedEnvelope .no .yes}
private def alternativeSignature := {pronounced with record.signature := .signedEnvelope .yes .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def contraryCognition : HandwrittenTestament.Review := {h with
  capacity.cognition := ⟨.pathologicalMentalDisorder .yes,.yes,.yes,.unknown,.unknown⟩}

private def contraryAge : HandwrittenTestament.Review := {h with capacity.completedAge := some 17}

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem both_statutory_form_routes_can_be_checked_independently_for_the_same_declaration :
    let contested := {both with notarial := some (delivered .openWriting (.anotherPerson "Beatrix Holt") w.id)}
    (ordinary pronounced).publicForm.established &&
    ({both with notarial := none}.privateForm).established &&
    both.publicForm.established && both.privateForm.established && both.capacityAndOrdinaryForm.established &&
    contested.publicForm.established && contested.privateForm.gaps.any (·.evidence == Evidence.disputed) &&
    ({both with holographic := some {h with declaration.will.id := "Anderes Testament"}}.privateForm).established false &&
    (ordinary pronounced 15).capacityAndOrdinaryForm.established false := by decide

theorem direct_declaration_and_personal_handover_are_distinct_ways_of_recording :
    (pronounced.directlyDeclared declaration).established && (pronounced.delivered declaration).established false &&
    ((delivered .openWriting).delivered declaration).established && (closed.delivered declaration).established &&
    ((delivered .openWriting).thirdPartyText declaration).established &&
    ((delivered .closedWriting).ordinary declaration (capacityAt 42)).established &&
    (let changed : Mode := match closed.mode with
       | .delivered d => .delivered {d with recordEstablishesActualHandover := .no}
       | m => m
     ({closed with mode := changed}.ordinary declaration (capacityAt 42)).established false) := by decide

theorem a_minor_may_declare_or_deliver_an_open_writing_but_not_a_closed_one :
    (pronounced.minorUsesAllowedMethod declaration (capacityAt 16)).established &&
    (openWritingCase.minorUsesAllowedMethod declaration (capacityAt 17)).established &&
    (closed.minorUsesAllowedMethod declaration (capacityAt 17)).established false &&
    (closed.ordinary declaration (capacityAt 17)).established false &&
    (ordinary openWritingCase 17).capacityAndOrdinaryForm.established := by decide

theorem the_notarial_reading_restriction_allows_only_a_direct_declaration :
    ((nonReader pronounced).nonReaderUsesAllowedMethod declaration).established &&
    ((nonReader openWritingCase).ordinary declaration (capacityAt 42)).established false &&
    ((nonReader closed).ordinary declaration (capacityAt 42)).established false &&
    (({pronounced with reading.reportsBeingUnableToRead := .yes}).nonReaderUsesAllowedMethod declaration).established &&
    openGuard ({closed with reading.notaryConvincedOfInabilityToRead := .unknown}.ordinary declaration (capacityAt 42)) &&
    ({pronounced with mode := .direct (.otherLegallySufficient .yes) .yes}.directlyDeclared declaration).established := by decide

theorem the_sealed_envelope_signature_and_the_electronic_record_need_their_own_legal_findings :
    (alternativeSignature.directlyDeclared declaration).established &&
    (alternativeUnsealed.directlyDeclared declaration).established false &&
    ({pronounced with record.signature := .absentAfterReview}.directlyDeclared declaration).established false &&
    ({pronounced with record.legallyAuthorizedNotaryForThisAct := .no}.directlyDeclared declaration).established false &&
    openGuard ({pronounced with record.medium := .electronic .unknown}.directlyDeclared declaration) &&
    ({pronounced with record.medium := .electronic .yes}.directlyDeclared declaration).established := by decide

theorem observed_open_or_closed_handover_is_distinct_from_the_permitted_method_of_execution :
    let minorClosed := ordinary closed 17
    let nonReaderOpen := ordinary (nonReader openWritingCase)
    minorClosed.publicForm.established false && nonReaderOpen.publicForm.established false &&
    minorClosed.findings.any (fun f => f.id == "2232-sealed-writing-actually-delivered" && f.supported) &&
    nonReaderOpen.findings.any (fun f => f.id == "2232-open-writing-actually-delivered" && f.supported) := by decide

theorem linked_disputes_block_only_the_conclusions_that_need_the_disputed_capacity_or_age :
    let disagreement := {ordinary pronounced with holographic := some contraryCognition}
    let sealedDisputed := {ordinary closed with holographic := some contraryAge}
    let openDisputed := {ordinary openWritingCase with holographic := some contraryAge}
    disagreement.publicForm.established && openGuard disagreement.capacityAndOrdinaryForm &&
    disagreement.capacityAndOrdinaryForm.gaps.any (·.evidence == Evidence.disputed) &&
    openGuard sealedDisputed.publicForm && openGuard sealedDisputed.capacityAndOrdinaryForm &&
    sealedDisputed.publicForm.gaps.any (·.evidence == Evidence.disputed) &&
    openGuard ({ordinary closed 17 with holographic := some h}.publicForm) &&
    openDisputed.publicForm.established && openDisputed.capacityAndOrdinaryForm.established := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"OTF-" ++ id,description,r.findings,some r.declaration.will.review.asOf,[],
    ["Die Anforderungen an die inhaltliche Gültigkeit der einzelnen letztwilligen Anordnungen sind gesondert zu prüfen."]⟩

def cases : List PackageCase := [
  row "NOTARIAL-DIRECT" "Der Erblasser erklärt seinen letzten Willen unmittelbar der beurkundenden Notarin."
    (ordinary pronounced),
  row "HANDWRITTEN" "Der Erblasser hat die vollständig eigenhändige Erklärung für diesen Fall unterzeichnet."
    {both with notarial := none},
  row "BOTH" "Die Erklärung wurde eigenhändig geschrieben und unterzeichnet. Dieselbe Person übergibt sie mit eigener Erklärung gegenüber der Notarin."
    both,
  row "DISPUTED-AUTHORSHIP" "Für dieselbe übergebene Schrift sind eigenhändige und fremde Urheberschaft zugleich belegt."
    {both with notarial := some (delivered .openWriting (.anotherPerson "Beatrix Holt") w.id)},
  row "DISPUTED-CAPACITY" "Zur selben Erklärung liegen zwei zugeordnete Befunde vor, die einander zur Testierfähigkeit widersprechen."
    {ordinary pronounced with holographic := some contraryCognition},
  row "OPEN-DELIVERY" "Die Erblasserin übergibt der Notarin mit der Erklärung über ihren letzten Willen eine von einer anderen Person verfasste offene Schrift."
    (ordinary openWritingCase),
  row "CLOSED-DELIVERY" "Die Erblasserin übergibt mit derselben Erklärung eine verschlossene Schrift."
    (ordinary closed),
  row "DISPUTED-AGE-CLOSED" "Die Übergabe einer verschlossenen Schrift steht fest. Die konkreten Altersbefunde widersprechen einander an der Volljährigkeitsgrenze."
    {ordinary closed with holographic := some contraryAge},
  row "DISPUTED-AGE-OPEN" "Die Schrift wurde nachweislich offen übergeben. Die beiden bekannten Altersbefunde liegen auf verschiedenen Seiten der Volljährigkeitsgrenze."
    {ordinary openWritingCase with holographic := some contraryAge},
  row "MINOR-DIRECT" "Die Minderjährige hat das sechzehnte Lebensjahr vollendet und erklärt den letzten Willen unmittelbar gegenüber der Notarin."
    (ordinary pronounced 16),
  row "MINOR-OPEN" "Die Minderjährige hat das siebzehnte Lebensjahr vollendet und übergibt die offene Schrift persönlich mit der erforderlichen Erklärung."
    (ordinary openWritingCase 17),
  row "MINOR-CLOSED" "Die Minderjährige übergibt die Schrift verschlossen mit einer Erklärung über ihren letzten Willen."
    (ordinary closed 17),
  row "NONREADER-DIRECT" "Die Notarin ist von der Lesebeschränkung überzeugt. Die Erblasserin erklärt ihren letzten Willen persönlich gegenüber der Notarin."
    (ordinary (nonReader pronounced)),
  row "NONREADER-DELIVERY" "Die Notarin ist von der Lesebeschränkung überzeugt. Die Erblasserin versucht die Errichtung durch Übergabe einer offenen Schrift."
    (ordinary (nonReader openWritingCase)),
  row "MISSING-HANDOVER-IN-THE-RECORD" "Die persönliche Übergabe ist in der Fallakte festgestellt. Die Niederschrift enthält die gesetzlich verlangte Feststellung der Übergabe nicht."
    (ordinary {openWritingCase with mode := match openWritingCase.mode with
      | .delivered d => .delivered {d with recordEstablishesActualHandover := .no}
      | m => m}),
  row "ENVELOPE-SIGNATURE" "Die Notarin hat die Aufschrift des verschlossenen Umschlags mit der Niederschrift unterschrieben."
    (ordinary alternativeSignature),
  row "UNSEALED-ENVELOPE" "Die Aufschrift ist unterzeichnet. Der gesetzlich erforderliche Verschluss des Umschlags fehlt ausdrücklich."
    (ordinary alternativeUnsealed),
  row "UNAUTHORIZED-NOTARY" "Die Niederschrift ist vorhanden. Für diese konkrete Beurkundung fehlt der Notarin die rechtliche Befugnis."
    (ordinary {pronounced with record.legallyAuthorizedNotaryForThisAct := .no}),
  row "ELECTRONIC-OPEN" "Die Niederschrift ist elektronisch aufgenommen. Die hierfür einschlägige Wirksamkeitsbeurteilung ist offen."
    (ordinary {pronounced with record.medium := .electronic .unknown})]

end Examples

def package : Package :=
  ⟨"ordinary-testament-forms","Ordentliche Testamentsformen nach §§ 2231–2233 BGB",Examples.cases⟩

end GermanLegalLean.BGB.OrdinaryTestamentForms
