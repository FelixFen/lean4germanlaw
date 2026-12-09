import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.Form

inductive FormKind where
  | written | electronic | text | authentication | notarial | other
  deriving BEq, DecidableEq, Repr

inductive Origin where
  | statutory | agreed
  deriving BEq, DecidableEq, Repr

/-- Which public authentication procedure the applicable statute admits.
    A restriction concerns the methods of authentication, not an independent
    substitute by notarial recording under § 129 IV. -/
inductive AuthenticationChoice where
  | unrestricted | paperOnly | qualifiedElectronicOnly | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DeclarationFacts where
  actualDocument : Evidence := .unknown
  handwrittenNameSignature : Evidence := .unknown
  certifiedPaperSignature : Evidence := .unknown
  certifiedPaperMark : Evidence := .unknown
  actualElectronicDocument : Evidence := .unknown
  addedName : Evidence := .unknown
  ownQualifiedSignature : Evidence := .unknown
  certifiedQualifiedSignature : Evidence := .unknown
  certifiedHandwrittenElectronicSignature : Evidence := .unknown
  certifiedHandwrittenElectronicMark : Evidence := .unknown
  otherElectronicSignature : Evidence := .unknown
  readable : Evidence := .unknown
  declarantNamed : Evidence := .unknown
  declarationOnMedium : Evidence := .unknown
  personallyAddressed : Evidence := .unknown
  sufficientlyAccessibleRetention : Evidence := .unknown
  unchangedReproduction : Evidence := .unknown
  deriving Repr

/-- Evidence must cover each declaration. The contract variant covers a
    specified counterparty on each side and two declarations. -/
inductive Declarations where
  | single (declaration : DeclarationFacts)
  | bilateral (first second : DeclarationFacts)
  deriving Repr

def Declarations.isContract : Declarations → Bool
  | .single _ => false
  | .bilateral _ _ => true

def Declarations.every (declarations : Declarations) (predicate : String → DeclarationFacts → Guard) :
    Guard :=
  match declarations with
  | .single p => predicate "Aussteller" p
  | .bilateral a b => .all [predicate "Erste Partei" a, predicate "Zweite Partei" b]

structure Facts where
  declarations : Declarations := .single {}
  samePaperDocument : Evidence := .unknown
  equalPaperDocuments : Evidence := .unknown
  signedOtherPartyCounterparts : Evidence := .unknown
  writtenEquivalentsMeetContractDocumentRule : Evidence := .unknown
  equalElectronicDocuments : Evidence := .unknown
  electronicReplacementExcluded : Evidence := .unknown
  authenticationChoice : AuthenticationChoice := .unknown
  jointNotarialRecording : Evidence := .unknown
  recordedOffer : Evidence := .unknown
  offerRecordedAt : Option Tick := none
  recordedAcceptance : Evidence := .unknown
  acceptanceRecordedAt : Option Tick := none
  judicialSettlement : Evidence := .unknown
  declarationsInProtocol : Evidence := .unknown
  protocolMeetsZPO : Evidence := .unknown
  agreedStandardLeftOpen : Evidence := .unknown
  agreedDefectConsequenceLeftOpen : Evidence := .unknown
  customAgreedFormMet : Evidence := .unknown
  otherStatutoryFormMet : Evidence := .unknown
  contraryWrittenIntent : Evidence := .unknown
  contraryElectronicIntent : Evidence := .unknown
  telecommunications : Evidence := .unknown
  exchangeOfLetters : Evidence := .unknown
  electronicOfferAcceptanceExchanged : Evidence := .unknown
  writtenRelaxationChosen : Evidence := .unknown
  electronicRelaxationChosen : Evidence := .unknown
  qualifiedSigningImpossibleForOneParty : Evidence := .unknown
  deriving Repr

structure Request where
  subject : String
  kind : FormKind
  origin : Origin
  requirementEstablished : Evidence := .unknown
  statutoryConsequenceVaries : Evidence := .unknown
  facts : Facts := {}
  deriving Repr

private def paperSignatureId := "bgb.126.1.1.signed-document"
private def commonDocumentId := "bgb.126.2.1.same-document"
private def counterpartId := "bgb.126.2.2.reciprocal-counterparts"
private def replaceByElectronicId := "bgb.126.3.1.electronic-replacement"
private def publicAsWrittenId := "bgb.126.4.1.public-authentication"
private def notarialAsWrittenId := "bgb.126.5.1.notarial-replacement"
private def qualifiedSignatureId := "bgb.126a.1.1.name-and-qualified-signature"
private def equalElectronicId := "bgb.126a.2.1.matching-electronic-documents"
private def textDeclarationId := "bgb.126b.1.readable-named-durable-medium"
private def retentionId := "bgb.126b.2.1.personal-retention"
private def reproductionId := "bgb.126b.2.2.unchanged-reproduction"
private def agreedDefaultId := "bgb.127.1.1.agreed-standard-default"
private def relaxedWrittenId := "bgb.127.2.1.written-relaxations"
private def demandWrittenId := "bgb.127.2.2.subsequent-written-documentation"
private def relaxedElectronicId := "bgb.127.3.1.electronic-relaxations"
private def demandElectronicId := "bgb.127.3.2.subsequent-electronic-or-written"
private def settlementId := "bgb.127a.1.judicial-settlement-record"
private def sequenceId := "bgb.128.1.sequential-notarial-records"
private def publicPaperId := "bgb.129.1.1.1.paper-authentication"
private def publicElectronicId := "bgb.129.1.1.2.qualified-electronic-authentication"
private def publicRestrictionId := "bgb.129.1.2.choice-restriction"
private def publicPaperMarkId := "bgb.129.2.1.certified-paper-mark"
private def publicHandElectronicId := "bgb.129.3.1.certified-handwritten-electronic"
private def notarialAsPublicId := "bgb.129.4.1.notarial-replacement"
private def statutoryNullityId := "bgb.125.1.statutory-form-invalidity"
private def agreedNullityId := "bgb.125.2.agreed-form-doubt-invalidity"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

private def contextual (onContract : Bool) (guard : Guard) : Guard :=
  if onContract then guard else .top

def signedPaper (role : String) (p : DeclarationFacts) : Guard :=
  .all [fact paperSignatureId (role ++ " hat eine einschlägige Urkunde") p.actualDocument,
    .any [fact paperSignatureId (role ++ " hat eigenhändig mit Namen unterschrieben")
        p.handwrittenNameSignature,
      fact paperSignatureId (role ++ " hat ein auf der Urkunde notariell beglaubigtes Handzeichen")
        p.certifiedPaperMark]]

def paperCounterparts (f : Facts) : Guard :=
  .all [fact counterpartId "Die Urkunden lauten gleich" f.equalPaperDocuments,
    fact counterpartId "Jede Partei hat die Urkunde für die andere Partei unterzeichnet"
      f.signedOtherPartyCounterparts]

def writtenPaper (f : Facts) : Guard :=
  .all [f.declarations.every signedPaper,
    contextual f.declarations.isContract
      (.any [fact commonDocumentId "Die Parteien haben dieselbe Urkunde unterzeichnet" f.samePaperDocument,
        paperCounterparts f])]

def namedElectronic (source role : String) (p : DeclarationFacts) : Guard :=
  .all [fact source (role ++ " hat ein einschlägiges elektronisches Dokument") p.actualElectronicDocument,
    fact source (role ++ " hat der Erklärung den eigenen Namen hinzugefügt") p.addedName]

def qualifiedElectronic (role : String) (p : DeclarationFacts) : Guard :=
  .all [namedElectronic qualifiedSignatureId role p,
    fact qualifiedSignatureId (role ++ " hat das Dokument mit eigener qualifizierter Signatur versehen")
      p.ownQualifiedSignature]

def electronicForm (f : Facts) : Guard :=
  .all [f.declarations.every qualifiedElectronic,
    contextual f.declarations.isContract
      (fact equalElectronicId "Beide Parteien signierten jeweils gleichlautende Dokumente"
        f.equalElectronicDocuments)]

def retention (role : String) (p : DeclarationFacts) : Guard :=
  .all [fact retentionId (role ++ " richtet die Erklärung persönlich an den Empfänger") p.personallyAddressed,
    fact retentionId (role ++ " ermöglicht Aufbewahrung oder Speicherung und zweckangemessenen Zugang")
      p.sufficientlyAccessibleRetention]

def reproduction (role : String) (p : DeclarationFacts) : Guard :=
  fact reproductionId (role ++ " nutzt ein Medium für unveränderte Wiedergabe") p.unchangedReproduction

def textForm (f : Facts) : Guard :=
  f.declarations.every fun role p =>
    .all [fact textDeclarationId (role ++ " gibt eine lesbare Erklärung ab") p.readable,
      fact textDeclarationId (role ++ " ist in der Erklärung genannt") p.declarantNamed,
      fact textDeclarationId (role ++ " hat die Erklärung auf dem konkret geprüften Datenträger abgegeben")
        p.declarationOnMedium,
      retention role p, reproduction role p]

def courtSettlementSubstitution (f : Facts) : Guard :=
  .all [fact settlementId "Gerichtlicher Vergleich liegt vor" f.judicialSettlement,
    fact settlementId "Die Erklärungen sind in das Protokoll aufgenommen" f.declarationsInProtocol,
    fact settlementId "Das Protokoll wurde nach der Zivilprozessordnung errichtet" f.protocolMeetsZPO]

def sequentialNotarization (f : Facts) : Guard :=
  let ordered := match f.offerRecordedAt, f.acceptanceRecordedAt with
    | some offer, some acceptance =>
      .check s!"Notariell beurkundete Annahme folgt dem Antrag ({offer} < {acceptance})" (offer < acceptance)
    | _, _ => fact sequenceId "Reihenfolge der notariellen Beurkundungen festgestellt" .unknown
  .all [.check "Es handelt sich um einen Vertrag" f.declarations.isContract,
    fact sequenceId "Antrag ist notariell beurkundet" f.recordedOffer,
    fact sequenceId "Annahme ist notariell beurkundet" f.recordedAcceptance,
    ordered]

def notarialForm (f : Facts) : Guard :=
  .any [fact notarialAsWrittenId "Alle betroffenen Erklärungen sind unmittelbar notariell beurkundet"
      f.jointNotarialRecording,
    sequentialNotarization f, courtSettlementSubstitution f]

def authenticatedPaperSignature (role : String) (p : DeclarationFacts) : Guard :=
  .all [fact publicPaperId (role ++ " hat die Erklärung schriftlich abgefasst") p.actualDocument,
    fact publicPaperId (role ++ " hat seine Unterschrift auf der Urkunde notariell beglaubigen lassen")
      p.certifiedPaperSignature]

def authenticatedPaperMark (role : String) (p : DeclarationFacts) : Guard :=
  .all [fact publicPaperMarkId (role ++ " hat die Erklärung schriftlich abgefasst") p.actualDocument,
    fact publicPaperMarkId (role ++ " unterzeichnete mittels notariell beglaubigten Handzeichens")
      p.certifiedPaperMark]

def authenticatedQualifiedElectronic (role : String) (p : DeclarationFacts) : Guard :=
  .all [qualifiedElectronic role p,
    fact publicElectronicId (role ++ " hat die eigene qualifizierte Signatur notariell beglaubigen lassen")
      p.certifiedQualifiedSignature]

def authenticatedHandwrittenElectronic (role : String) (p : DeclarationFacts) : Guard :=
  .all [fact publicHandElectronicId (role ++ " hat die Erklärung in einem elektronischen Dokument")
      p.actualElectronicDocument,
    .any [fact publicHandElectronicId (role ++ " nutzte eigenhändige beglaubigte elektronische Namensunterschrift")
        p.certifiedHandwrittenElectronicSignature,
      fact publicHandElectronicId (role ++ " nutzte eigenhändiges beglaubigtes elektronisches Handzeichen")
        p.certifiedHandwrittenElectronicMark]]

private def authenticationAllows (label : String) (choice : AuthenticationChoice)
    (paper electronic unrestricted : Bool) : Guard :=
  let evidence := match choice with
    | .unrestricted => if unrestricted then .yes else .no
    | .paperOnly => if paper then .yes else .no
    | .qualifiedElectronicOnly => if electronic then .yes else .no
    | .unknown => .unknown
    | .disputed => .disputed
  fact publicRestrictionId label evidence

def authenticationForm (f : Facts) : Guard :=
  let method := fun role p => .any [
    .all [authenticationAllows "Öffentliche Beglaubigung auf Papier zugelassen" f.authenticationChoice true false true,
      .any [authenticatedPaperSignature role p, authenticatedPaperMark role p]],
    .all [authenticationAllows "Beglaubigung der qualifizierten elektronischen Signatur zugelassen"
        f.authenticationChoice false true true, authenticatedQualifiedElectronic role p],
    .all [authenticationAllows "Keine gesetzliche Beschränkung auf eine Methode des § 129 Absatz 1"
        f.authenticationChoice false false true, authenticatedHandwrittenElectronic role p]]
  .any [f.declarations.every method, notarialForm f]

def authenticatedEquivalentWriting (f : Facts) : Guard :=
  let authenticated := fun role p => .any [authenticatedQualifiedElectronic role p,
    authenticatedHandwrittenElectronic role p]
  let suitable := fun role p => .any [signedPaper role p, authenticated role p]
  let atLeastOneAuthenticated := match f.declarations with
    | .single a => authenticated "Aussteller" a
    | .bilateral a b => .any [authenticated "Erste Partei" a, authenticated "Zweite Partei" b]
  .all [atLeastOneAuthenticated, f.declarations.every suitable,
    contextual f.declarations.isContract (fact publicAsWrittenId
      "Schriftformäquivalente und gegebenenfalls Papierurkunden erfüllen die Urkundenanordnung des Vertrags"
      f.writtenEquivalentsMeetContractDocumentRule)]

def electronicWrittenReplacement (f : Facts) : Guard :=
  .all [.deny (fact replaceByElectronicId "Gesetz schließt den Ersatz nach § 126 Absatz 3 aus"
      f.electronicReplacementExcluded), electronicForm f]

def writtenForm (f : Facts) : Guard :=
  .any [writtenPaper f, electronicWrittenReplacement f,
    authenticatedEquivalentWriting f, notarialForm f]

def normForm (r : Request) : Guard :=
  let f := r.facts
  match r.kind with
  | .written => writtenForm f
  | .electronic => electronicForm f
  | .text => textForm f
  | .authentication => authenticationForm f
  | .notarial => notarialForm f
  | .other => fact statutoryNullityId "Die besondere Formvorschrift wurde nach gesonderter Prüfung eingehalten"
      f.otherStatutoryFormMet

def agreedStandardOpen (r : Request) : Guard :=
  .all [.check "Vereinbart ist Schriftform, elektronische Form oder Textform"
      (r.kind == .written || r.kind == .electronic || r.kind == .text),
    fact agreedDefaultId "Die Auslegung ergibt keinen eigenen Formstandard" r.facts.agreedStandardLeftOpen]

def relaxedWriting (f : Facts) : Guard :=
  .all [.deny (fact relaxedWrittenId "Abweichender Wille zu den Schriftformerleichterungen"
      f.contraryWrittenIntent),
    .any [fact relaxedWrittenId "Die Erklärungen wurden telekommunikativ übermittelt" f.telecommunications,
      .all [.check "Es handelt sich um einen Vertrag" f.declarations.isContract,
        fact relaxedWrittenId "Zur Erklärung haben die Parteien Briefe gewechselt" f.exchangeOfLetters]]]

def relaxedElectronic (f : Facts) : Guard :=
  let differentlySigned := f.declarations.every fun role p =>
    .all [namedElectronic relaxedElectronicId role p,
      fact relaxedElectronicId (role ++ " hat eine andere elektronische Signatur verwendet")
        p.otherElectronicSignature]
  let signatures := f.declarations.every fun role p =>
    .all [fact relaxedElectronicId (role ++ " hat ein einschlägiges elektronisches Dokument")
        p.actualElectronicDocument,
      .any [fact relaxedElectronicId (role ++ " hat qualifiziert signiert") p.ownQualifiedSignature,
        fact relaxedElectronicId (role ++ " hat elektronisch signiert") p.otherElectronicSignature]]
  let exchanged := .all [.check "Es handelt sich um einen Vertrag" f.declarations.isContract,
    fact relaxedElectronicId "Elektronisches Angebot und elektronische Annahme wurden ausgetauscht"
      f.electronicOfferAcceptanceExchanged, signatures]
  .all [.deny (fact relaxedElectronicId "Abweichender Wille zu den elektronischen Formerleichterungen"
      f.contraryElectronicIntent),
    .any [.all [differentlySigned, contextual f.declarations.isContract
      (fact equalElectronicId "Die anders signierten Vertragsurkunden lauten gleich" f.equalElectronicDocuments)],
      exchanged]]

def agreedForm (r : Request) : Guard :=
  let defaultStandard := agreedStandardOpen r
  let ordinary := .all [defaultStandard, normForm r]
  let custom := .all [.deny defaultStandard,
    fact agreedDefaultId "Die gesondert ermittelten Formerfordernisse der Vereinbarung sind erfüllt"
      r.facts.customAgreedFormMet]
  let relaxed := match r.kind with
    | .written => relaxedWriting r.facts
    | .electronic => relaxedElectronic r.facts
    | _ => .bottom
  .any [ordinary, custom, relaxed]

def required (r : Request) : Guard :=
  fact (if r.origin == .statutory then statutoryNullityId else agreedNullityId)
    "Die bezeichnete Form ist für dieses Rechtsgeschäft vorgeschrieben" r.requirementEstablished

def formCompliance (r : Request) : Guard :=
  match r.origin with
  | .statutory => normForm r
  | .agreed => agreedForm r

def formDefect (r : Request) : Guard := .all [required r, .deny (formCompliance r)]

def nullity (r : Request) : Guard :=
  let consequence := match r.origin with
    | .statutory => .deny (fact statutoryNullityId
        "Für den gesetzlichen Formmangel greift eine Sonderregel mit anderer Folge"
        r.statutoryConsequenceVaries)
    | .agreed => fact agreedNullityId "Die Parteien ließen die Rechtsfolge des Formmangels im Zweifel offen"
        r.facts.agreedDefectConsequenceLeftOpen
  .all [formDefect r, consequence]

def chosenWrittenRelaxation (r : Request) : Guard :=
  .all [required r, .check "Vereinbarte Schriftform" (r.origin == .agreed && r.kind == .written),
    relaxedWriting r.facts, fact demandWrittenId "Die erleichterte Schriftform wurde gewählt"
      r.facts.writtenRelaxationChosen]

def chosenElectronicRelaxation (r : Request) : Guard :=
  .all [required r, .check "Vereinbarte elektronische Form" (r.origin == .agreed && r.kind == .electronic),
    relaxedElectronic r.facts, fact demandElectronicId "Die erleichterte elektronische Form wurde gewählt"
      r.facts.electronicRelaxationChosen]

def mayDemandElectronic (r : Request) : Guard :=
  .all [chosenElectronicRelaxation r, .deny (fact demandElectronicId
    "Mindestens einer Partei ist die Signierung nach § 126a unmöglich"
    r.facts.qualifiedSigningImpossibleForOneParty)]

def mayDemandWrittenSubstitute (r : Request) : Guard :=
  .all [chosenElectronicRelaxation r, fact demandElectronicId
    "Mindestens einer Partei ist die Signierung nach § 126a unmöglich"
    r.facts.qualifiedSigningImpossibleForOneParty]

private def notice (r : Request) (id : String) (sources : List String) (outcome : String)
    (guard : Guard) : Branch String :=
  { id, sources, subject := r.subject, outcome, guard }

def branches (r : Request) : List (Branch String) :=
  let f := r.facts
  let allDeclarations := f.declarations.every
  let formSources := match r.kind with
    | .written => [paperSignatureId, commonDocumentId, counterpartId, replaceByElectronicId,
        publicAsWrittenId, notarialAsWrittenId, qualifiedSignatureId, equalElectronicId,
        publicElectronicId, publicHandElectronicId, settlementId, sequenceId]
    | .electronic => [qualifiedSignatureId, equalElectronicId]
    | .text => [textDeclarationId, retentionId, reproductionId]
    | .authentication => [publicPaperId, publicElectronicId, publicRestrictionId, publicPaperMarkId,
        publicHandElectronicId, notarialAsPublicId, qualifiedSignatureId, settlementId, sequenceId]
    | .notarial => [settlementId, sequenceId]
    | .other => []
  let applicable := required r
  let sources := if r.origin == .statutory then statutoryNullityId :: formSources else
    let relaxationSources := match r.kind with
      | .written => [relaxedWrittenId]
      | .electronic => [relaxedElectronicId]
      | _ => []
    [agreedNullityId, agreedDefaultId] ++ relaxationSources ++ formSources
  let checked := fun id refs label construction => notice r id refs label (.all [applicable, construction])
  let standard := if r.origin == .statutory then .top else agreedStandardOpen r
  let withinStandard := fun id refs label construction =>
    checked id refs label (.all [standard, construction])
  let contract := .check "Es handelt sich um einen Vertrag" f.declarations.isContract
  let written := [
    withinStandard "f-written-paper" [paperSignatureId, commonDocumentId, counterpartId]
      "Schriftform durch die Urkunde mit Unterschrift oder beglaubigtem Handzeichen gewahrt"
      (writtenPaper f),
    withinStandard "f-counterparts" [paperSignatureId, counterpartId]
      "Schriftformvertrag mit gleichlautenden Gegenstücken" (.all [contract,
        allDeclarations signedPaper, paperCounterparts f]),
    withinStandard "f-written-qes" [replaceByElectronicId, qualifiedSignatureId, equalElectronicId]
      "Elektronischer Ersatz der Schriftform erfüllt" (electronicWrittenReplacement f),
    withinStandard "f-written-auth" [publicAsWrittenId, publicElectronicId, publicHandElectronicId,
        qualifiedSignatureId]
      "Die elektronisch beglaubigte Erklärung gilt als schriftliche Erklärung"
      (authenticatedEquivalentWriting f),
    withinStandard "f-written-notarial" [notarialAsWrittenId, settlementId, sequenceId]
      "Notarielle Form ersetzt die Schriftform" (notarialForm f)]
  let text := [
    withinStandard "f-text-retention" [retentionId]
      "Persönlich adressierte Erklärung kann ausreichend lange gespeichert oder aufbewahrt werden"
      (allDeclarations retention),
    withinStandard "f-text-unchanged" [reproductionId] "Medium gibt die Erklärung unverändert wieder"
      (allDeclarations reproduction),
    withinStandard "f-text-requirements" [textDeclarationId, retentionId, reproductionId]
      "Voraussetzungen der Textform erfüllt" (textForm f)]
  let electronic := [
    withinStandard "f-qualified-signatures" [qualifiedSignatureId]
      "Jeweils Name und eigene qualifizierte elektronische Signatur vorhanden"
      (allDeclarations qualifiedElectronic),
    withinStandard "f-equal-electronic" [qualifiedSignatureId, equalElectronicId]
      "Die Parteien haben jeweils gleichlautende elektronische Dokumente qualifiziert signiert"
      (.all [contract, electronicForm f])]
  let authentication := [
    withinStandard "f-public-paper" [publicPaperId, publicRestrictionId] "Papierbeglaubigung erfüllt"
      (.all [authenticationAllows "Papierbeglaubigung zugelassen" f.authenticationChoice true false true,
        allDeclarations authenticatedPaperSignature]),
    withinStandard "f-public-mark" [publicPaperId, publicPaperMarkId, publicRestrictionId]
      "Beglaubigtes Handzeichen erfüllt die Anforderungen des Papierwegs"
      (.all [authenticationAllows "Papierbeglaubigung zugelassen" f.authenticationChoice true false true,
        allDeclarations authenticatedPaperMark]),
    withinStandard "f-public-qualified" [publicElectronicId, publicRestrictionId, qualifiedSignatureId]
      "Beglaubigung der qualifizierten elektronischen Signatur erfüllt"
      (.all [authenticationAllows "Qualifizierte elektronische Beglaubigung zugelassen" f.authenticationChoice false true true,
        allDeclarations authenticatedQualifiedElectronic]),
    withinStandard "f-public-handwritten" [publicHandElectronicId, publicRestrictionId]
      "Eigenhändige elektronische Beglaubigung gilt als öffentliche Beglaubigung"
      (.all [authenticationAllows "Kein gesetzlich beschränkter Beglaubigungsweg"
          f.authenticationChoice false false true, allDeclarations authenticatedHandwrittenElectronic]),
    withinStandard "f-public-notarial" [notarialAsPublicId, settlementId, sequenceId]
      "Notarielle Form ersetzt öffentliche Beglaubigung" (notarialForm f)]
  let notarial := [
    withinStandard "f-judicial-settlement" [settlementId] "ZPO-Protokoll ersetzt notarielle Beurkundung"
      (courtSettlementSubstitution f),
    withinStandard "f-notarial-sequence" [sequenceId] "Aufeinanderfolgende Beurkundung von Antrag und Annahme genügt"
      (sequentialNotarization f)]
  let specific := match r.kind with
    | .written => written ++ notarial
    | .electronic => electronic
    | .text => text
    | .authentication => authentication ++ notarial
    | .notarial => notarial
    | .other => []
  let agreed := if r.origin == .statutory then [] else
    [
      checked "f-agreed-default" [agreedDefaultId] "Gesetzlicher Formstandard gilt im Zweifel"
        (agreedStandardOpen r)] ++
    match r.kind with
    | .written => [
      checked "f-agreed-written-relaxed" [relaxedWrittenId] "Vereinbarte Schriftform durch Erleichterung gewahrt"
        (relaxedWriting f),
      notice r "f-demand-writing" [demandWrittenId]
        "Nachträgliche Beurkundung entsprechend § 126 kann verlangt werden" (chosenWrittenRelaxation r)]
    | .electronic => [
      checked "f-agreed-electronic-relaxed" [relaxedElectronicId] "Vereinbarte elektronische Form durch Erleichterung gewahrt"
        (relaxedElectronic f),
      notice r "f-demand-qes" [demandElectronicId]
        "Nachträgliche elektronische Signierung entsprechend § 126a kann verlangt werden" (mayDemandElectronic r),
      notice r "f-demand-qes-substitute" [demandElectronicId]
        "Nachträgliche Beurkundung entsprechend § 126 kann bei Unmöglichkeit verlangt werden"
        (mayDemandWrittenSubstitute r)]
    | _ => []
  [checked "f-form-compliance" sources "Bezeichnete Formanforderung erfüllt" (formCompliance r),
    notice r "f-form-defect" sources "Bezeichnete Formanforderung verfehlt" (formDefect r),
    notice r "f-form-nullity" sources "Nichtigkeit wegen des bezeichneten Formmangels" (nullity r)] ++
    specific ++ agreed

/-- An established form defect differs from a missing proof of compliance. -/
theorem defectExcludesCompliance (r : Request) :
    (formDefect r).Holds true → ¬ (formCompliance r).Holds true := by
  intro defect compliant
  have negative : (formCompliance r).established false = true :=
    (Guard.established_iff _ _).mpr defect.2
  have positive : (formCompliance r).established true = true :=
    (Guard.established_iff _ _).mpr compliant
  exact guardNoBoth _ positive negative
where
  guardNoBoth (g : Guard) : g.established true = true → g.established false = true → False := by
    induction g with
    | atom p => cases p with
      | mk label evidence basis sources => cases evidence <;> simp [Guard.established]
    | constant b => cases b <;> simp [Guard.established]
    | neg g ih =>
      intro affirmative negative
      exact ih negative affirmative
    | conj left right ihL ihR =>
      simp only [Guard.established, if_true, Bool.false_eq_true, if_false,
        Bool.and_eq_true, Bool.or_eq_true]
      rintro ⟨hl, hr⟩ (nl | nr)
      · exact ihL hl nl
      · exact ihR hr nr
    | disj left right ihL ihR =>
      simp only [Guard.established, if_true, Bool.false_eq_true, if_false,
        Bool.and_eq_true, Bool.or_eq_true]
      rintro (hl | hr) ⟨nl, nr⟩
      · exact ihL hl nl
      · exact ihR hr nr

private def noDeclaration : DeclarationFacts := {
  actualDocument := .no, handwrittenNameSignature := .no, certifiedPaperSignature := .no,
  certifiedPaperMark := .no, actualElectronicDocument := .no, addedName := .no,
  ownQualifiedSignature := .no, certifiedQualifiedSignature := .no,
  certifiedHandwrittenElectronicSignature := .no, certifiedHandwrittenElectronicMark := .no,
  otherElectronicSignature := .no, readable := .no, declarantNamed := .no, declarationOnMedium := .no,
  personallyAddressed := .no, sufficientlyAccessibleRetention := .no, unchangedReproduction := .no }

/-- Defaults for the closed examples only. Unspecified evidence in an actual
    request is unknown. -/
private def closedFacts : Facts := {
  declarations := .single noDeclaration,
  samePaperDocument := .no, equalPaperDocuments := .no, signedOtherPartyCounterparts := .no,
  writtenEquivalentsMeetContractDocumentRule := .no, equalElectronicDocuments := .no,
  electronicReplacementExcluded := .no, authenticationChoice := .unrestricted,
  jointNotarialRecording := .no, recordedOffer := .no, recordedAcceptance := .no,
  judicialSettlement := .no, declarationsInProtocol := .no, protocolMeetsZPO := .no,
  agreedStandardLeftOpen := .yes, agreedDefectConsequenceLeftOpen := .yes,
  customAgreedFormMet := .no, otherStatutoryFormMet := .no,
  contraryWrittenIntent := .no, contraryElectronicIntent := .no, telecommunications := .no,
  exchangeOfLetters := .no, electronicOfferAcceptanceExchanged := .no,
  writtenRelaxationChosen := .no, electronicRelaxationChosen := .no,
  qualifiedSigningImpossibleForOneParty := .no }

private def statute (kind : FormKind) (facts : Facts) : Request := {
  subject := "Rechtsgeschäft X", kind, origin := .statutory, facts,
  requirementEstablished := .yes, statutoryConsequenceVaries := .no }

private def convention (kind : FormKind) (facts : Facts) : Request := {
  subject := "Rechtsgeschäft X", kind, origin := .agreed, facts, requirementEstablished := .yes }

private def paperDeclaration : DeclarationFacts := {
  noDeclaration with actualDocument := .yes, handwrittenNameSignature := .yes }

private def markedPaperDeclaration : DeclarationFacts := {
  noDeclaration with actualDocument := .yes, certifiedPaperMark := .yes }

private def qesDeclaration : DeclarationFacts := {
  noDeclaration with actualElectronicDocument := .yes, addedName := .yes, ownQualifiedSignature := .yes }

private def certifiedQesDeclaration : DeclarationFacts := {
  qesDeclaration with certifiedQualifiedSignature := .yes }

private def certifiedElectronicMark : DeclarationFacts := {
  noDeclaration with actualElectronicDocument := .yes, certifiedHandwrittenElectronicMark := .yes }

private def durableDeclaration : DeclarationFacts := {
  noDeclaration with
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

private def ordinaryESignDeclaration : DeclarationFacts := {
  qesDeclaration with ownQualifiedSignature := .no, otherElectronicSignature := .yes }

private def paperContract := statute .written { closedFacts with
  declarations := .bilateral paperDeclaration markedPaperDeclaration, samePaperDocument := .yes }

private def counterpartContract := statute .written { closedFacts with
  declarations := .bilateral paperDeclaration paperDeclaration,
  equalPaperDocuments := .yes, signedOtherPartyCounterparts := .yes }

private def unsignedContract := statute .written { closedFacts with
  declarations := .bilateral paperDeclaration noDeclaration, samePaperDocument := .yes }

private def qesToWritten := statute .written { closedFacts with declarations := .single qesDeclaration }

private def qesExcluded := statute .written { qesToWritten.facts with electronicReplacementExcluded := .yes }

private def certifiedToWritten := statute .written { qesExcluded.facts with
  declarations := .single certifiedQesDeclaration }

private def handElectronicToWritten := statute .written { qesExcluded.facts with
  declarations := .single certifiedElectronicMark }

private def notarialToWritten := statute .written { closedFacts with jointNotarialRecording := .yes }

private def qesContract := statute .electronic { closedFacts with
  declarations := .bilateral qesDeclaration qesDeclaration, equalElectronicDocuments := .yes }

private def qesContractNameMissing := statute .electronic { qesContract.facts with
  declarations := .bilateral qesDeclaration { qesDeclaration with addedName := .no } }

private def durableText := statute .text { closedFacts with declarations := .single durableDeclaration }

private def mutableText := statute .text { closedFacts with
  declarations := .single { durableDeclaration with unchangedReproduction := .no } }

private def notOnMedium := statute .text { closedFacts with
  declarations := .single { durableDeclaration with declarationOnMedium := .no } }

private def durableRecipientUnknown := statute .text { closedFacts with
  declarations := .single { durableDeclaration with personallyAddressed := .unknown } }

private def writtenTelecommunication := convention .written { closedFacts with
  telecommunications := .yes, writtenRelaxationChosen := .yes }

private def writtenLetters := convention .written { closedFacts with
  declarations := .bilateral noDeclaration noDeclaration,
  exchangeOfLetters := .yes, writtenRelaxationChosen := .yes }

private def stricterWriting := convention .written { writtenTelecommunication.facts with
  contraryWrittenIntent := .yes }

private def stricterWritingWithSpecifiedEffect := convention .written { stricterWriting.facts with
  agreedDefectConsequenceLeftOpen := .no }

private def customWriting := convention .written { stricterWriting.facts with
  agreedStandardLeftOpen := .no, customAgreedFormMet := .yes }

private def otherElectronicSignature := convention .electronic { closedFacts with
  declarations := .single ordinaryESignDeclaration, electronicRelaxationChosen := .yes }

private def electronicExchange := convention .electronic { closedFacts with
  declarations := .bilateral ordinaryESignDeclaration ordinaryESignDeclaration,
  electronicOfferAcceptanceExchanged := .yes, electronicRelaxationChosen := .yes,
  qualifiedSigningImpossibleForOneParty := .yes }

private def electronicExchangeUnsigned := convention .electronic { electronicExchange.facts with
  declarations := .bilateral ordinaryESignDeclaration
    { ordinaryESignDeclaration with otherElectronicSignature := .no } }

private def electronicExchangeExcluded := convention .electronic { electronicExchange.facts with
  contraryElectronicIntent := .yes }

private def judicialProtocol := statute .notarial { closedFacts with
  judicialSettlement := .yes, declarationsInProtocol := .yes, protocolMeetsZPO := .yes }

private def judicialProtocolDeficient := statute .notarial { judicialProtocol.facts with protocolMeetsZPO := .no }

private def notarialSequence := statute .notarial { closedFacts with
  declarations := .bilateral noDeclaration noDeclaration, recordedOffer := .yes,
  offerRecordedAt := some 10, recordedAcceptance := .yes, acceptanceRecordedAt := some 11 }

private def notarialSequenceReversed := statute .notarial { notarialSequence.facts with
  acceptanceRecordedAt := some 9 }

private def paperAuthentication := statute .authentication { closedFacts with
  declarations := .single { paperDeclaration with certifiedPaperSignature := .yes },
  authenticationChoice := .paperOnly }

private def paperMarkAuthentication := statute .authentication { closedFacts with
  declarations := .single markedPaperDeclaration, authenticationChoice := .paperOnly }

private def paperExcluded := statute .authentication { paperAuthentication.facts with
  authenticationChoice := .qualifiedElectronicOnly }

private def qesAuthentication := statute .authentication { closedFacts with
  declarations := .single certifiedQesDeclaration, authenticationChoice := .qualifiedElectronicOnly }

private def handElectronicAuthentication := statute .authentication { closedFacts with
  declarations := .single certifiedElectronicMark }

private def nameElectronicAuthentication := statute .authentication { closedFacts with
  declarations := .single { noDeclaration with
    actualElectronicDocument := .yes, certifiedHandwrittenElectronicSignature := .yes } }

private def authenticatedByNotary := statute .authentication { closedFacts with
  authenticationChoice := .paperOnly, jointNotarialRecording := .yes }

private def possibleSignature := statute .written { closedFacts with
  declarations := .single { paperDeclaration with handwrittenNameSignature := .unknown } }

private def specialStatute : Request := { unsignedContract with statutoryConsequenceVaries := .yes }

private def supported (r : Request) (id : String) : Bool :=
  (branches r).any fun branch => branch.id == id && branch.supported

private def isOpen (guard : Guard) : Bool :=
  !guard.established true && !guard.established false

theorem paperAndCounterpartCases :
    (writtenPaper paperContract.facts).established = true ∧
    (writtenPaper counterpartContract.facts).established = true ∧
    (nullity unsignedContract).established = true := by decide

theorem equivalentWrittenCases :
    (electronicWrittenReplacement qesToWritten.facts).established = true ∧
    (nullity qesExcluded).established = true ∧
    (authenticatedEquivalentWriting certifiedToWritten.facts).established = true ∧
    (authenticatedEquivalentWriting handElectronicToWritten.facts).established = true ∧
    (notarialForm notarialToWritten.facts).established = true := by decide

theorem qualifiedContractCases :
    (formCompliance qesContract).established = true ∧
    (nullity qesContractNameMissing).established = true := by decide

theorem durableMediumCases :
    (formCompliance durableText).established = true ∧
    (nullity mutableText).established = true ∧
    (nullity notOnMedium).established = true ∧ isOpen (nullity durableRecipientUnknown) = true := by decide

theorem agreedWrittenCases :
    (formCompliance writtenLetters).established = true ∧
    (chosenWrittenRelaxation writtenTelecommunication).established = true ∧
    (nullity writtenTelecommunication).established = false ∧
    (nullity stricterWriting).established = true ∧
    (formDefect stricterWritingWithSpecifiedEffect).established = true ∧
    (nullity stricterWritingWithSpecifiedEffect).established = false ∧
    (formCompliance customWriting).established = true := by decide

theorem agreedElectronicCases :
    (formCompliance otherElectronicSignature).established = true ∧
    (mayDemandElectronic otherElectronicSignature).established = true ∧
    (formCompliance electronicExchange).established = true ∧
    (mayDemandWrittenSubstitute electronicExchange).established = true ∧
    (mayDemandElectronic electronicExchange).established = false ∧
    (nullity electronicExchangeUnsigned).established = true ∧
    (nullity electronicExchangeExcluded).established = true := by decide

theorem notarialCases :
    (courtSettlementSubstitution judicialProtocol.facts).established = true ∧
    (nullity judicialProtocolDeficient).established = true ∧
    (sequentialNotarization notarialSequence.facts).established = true ∧
    (nullity notarialSequenceReversed).established = true := by decide

theorem authenticatingCases :
    (authenticationForm paperAuthentication.facts).established = true ∧
    (authenticationForm paperMarkAuthentication.facts).established = true ∧
    (nullity paperExcluded).established = true ∧
    (authenticationForm qesAuthentication.facts).established = true ∧
    (authenticationForm handElectronicAuthentication.facts).established = true ∧
    (authenticationForm nameElectronicAuthentication.facts).established = true ∧
    (authenticationForm authenticatedByNotary.facts).established = true := by decide

theorem specialAndOpenCases :
    isOpen (nullity possibleSignature) = true ∧
    (formDefect specialStatute).established = true ∧
    (nullity specialStatute).established = false := by decide

theorem exportedBranchesWitnessed :
    supported paperContract "f-written-paper" = true ∧
    supported qesExcluded "f-form-nullity" = true ∧
    supported writtenTelecommunication "f-demand-writing" = true ∧
    supported electronicExchange "f-demand-qes-substitute" = true ∧
    supported paperExcluded "f-public-paper" = false := by decide

private def demo (id description : String) (request : Request) : PackageCase :=
  { id, description, findings := branches request }

def package : Package := {
  id := "form", title := "Gesetzliche und vereinbarte Form nach §§ 125–129 BGB", cases := [
    demo "F-PAPER" "Zwei ausstellende Parteien unterzeichnen dieselbe Urkunde durch Namensunterschrift und beglaubigtes Handzeichen." paperContract,
    demo "F-COUNTERPART" "Die Parteien unterzeichnen jeweils das gleichlautende Gegenstück für die andere Partei." counterpartContract,
    demo "F-UNSIGNED" "Eine Partei hat dieselbe Papierurkunde nicht unterzeichnet. Gleichwertige Formwege sind ausgeschlossen." unsignedContract,
    demo "F-QES" "Der Aussteller fügt den Namen hinzu und versieht die elektronische Erklärung mit eigener QES. Der Ersatz ist gesetzlich eröffnet." qesToWritten,
    demo "F-QES-EXCLUDED" "Das anwendbare Gesetz schließt den elektronischen Ersatz nach § 126 Absatz 3 aus." qesExcluded,
    demo "F-CERTIFIED-QES-WRITTEN" "Eine nach § 129 Absatz 1 Satz 1 Nummer 2 öffentlich beglaubigte elektronische Erklärung gilt als schriftlich." certifiedToWritten,
    demo "F-CERTIFIED-HAND-WRITTEN" "Ein eigenhändiges elektronisches Handzeichen wurde notariell beglaubigt." handElectronicToWritten,
    demo "F-WRITTEN-NOTARIAL" "Die allein betroffene Erklärung wurde notariell beurkundet." notarialToWritten,
    demo "F-QES-CONTRACT" "Beide Parteien signieren jeweils gleichlautende Dokumente mit eigenem Namen und eigener QES." qesContract,
    demo "F-QES-NAME-MISSING" "Eine Partei signiert elektronisch qualifiziert, fügt ihren Namen der Erklärung aber nicht hinzu." qesContractNameMissing,
    demo "F-TEXT" "Die lesbare, persönlich adressierte Erklärung nennt den Aussteller. Das Medium erlaubt ausreichend lange Speicherung und unveränderte Wiedergabe." durableText,
    demo "F-TEXT-ALTERABLE" "Das Medium ist ausdrücklich für unveränderte Wiedergabe ungeeignet." mutableText,
    demo "F-TEXT-NO-MEDIUM" "Die benannte, lesbare Erklärung erscheint nur in einer flüchtigen Anzeige. Sie wird auf dem geprüften dauerhaften Datenträger ausdrücklich nicht abgegeben." notOnMedium,
    demo "F-TEXT-ADDRESS-OPEN" "Die persönliche Adressierung der Erklärung ist unklar." durableRecipientUnknown,
    demo "F-AGREED-TELECOM" "Die Parteien wählen für vereinbarte Schriftform die telekommunikative Übermittlung. Ein entgegenstehender Wille ist ausgeschlossen." writtenTelecommunication,
    demo "F-AGREED-LETTERS" "Die Parteien wählen für den Vertrag den Briefwechsel und bestimmen keine strengere Form." writtenLetters,
    demo "F-AGREED-STRICT" "Eine ausdrücklich vereinbarte strengere Anforderung schließt die telekommunikative Erleichterung aus. Die Vereinbarung lässt die Folge des Formmangels offen." stricterWriting,
    demo "F-AGREED-EFFECT" "Die Form scheitert. Die Parteien haben die Folgen des Formmangels eigenständig bestimmt." stricterWritingWithSpecifiedEffect,
    demo "F-AGREED-CUSTOM" "Die Parteien vereinbaren einen eigenen Formstandard, dessen Einhaltung ausdrücklich festgestellt ist." customWriting,
    demo "F-AGREED-SIGNED" "Für vereinbarte elektronische Form wird eine andere Signatur auf dem elektronischen Dokument gewählt." otherElectronicSignature,
    demo "F-AGREED-EXCHANGE" "Die Parteien tauschen separat elektronisch signierte Angebots- und Annahmeerklärungen aus. Einer Partei ist die Signierung nach § 126a unmöglich." electronicExchange,
    demo "F-AGREED-EXCHANGE-UNSIGNED" "Die Parteien tauschen elektronische Angebots- und Annahmeerklärungen aus. Die Annahme ist ausdrücklich unsigniert." electronicExchangeUnsigned,
    demo "F-AGREED-EXCHANGE-EXCLUDED" "Ein ausdrücklich abweichender Wille schließt die vereinfachte elektronische Form für den Vertrag aus." electronicExchangeExcluded,
    demo "F-JUDICIAL" "Die Erklärungen eines gerichtlichen Vergleichs sind in einem ordnungsgemäßen ZPO-Protokoll aufgenommen." judicialProtocol,
    demo "F-JUDICIAL-DEFECT" "Die Protokollierung erfüllt die gesetzlich vorausgesetzten ZPO-Anforderungen ausdrücklich nicht." judicialProtocolDeficient,
    demo "F-NOTARIAL-SEQUENCE" "Der Antrag wurde zu t=10 beurkundet, die Annahme erst danach zu t=11." notarialSequence,
    demo "F-NOTARIAL-REVERSE" "Die bezeichnete Annahme wurde schon vor dem Antrag beurkundet." notarialSequenceReversed,
    demo "F-PUBLIC-PAPER" "Die zulässige Papierbeglaubigung betrifft die Unterschrift unter der schriftlichen Erklärung." paperAuthentication,
    demo "F-PUBLIC-MARK" "Der Aussteller verwendet auf seiner schriftlichen Erklärung ein notariell beglaubigtes Handzeichen." paperMarkAuthentication,
    demo "F-PUBLIC-PAPER-EXCLUDED" "Das Gesetz lässt nur die elektronische Methode zu. Es liegt lediglich Papierbeglaubigung vor." paperExcluded,
    demo "F-PUBLIC-QES" "Die zugelassene elektronische Erklärung trägt die eigene, von einem Notar beglaubigte QES." qesAuthentication,
    demo "F-PUBLIC-HAND-ELECTRONIC" "Eigenhändiges elektronisches Handzeichen ist auf dem elektronischen Dokument notariell beglaubigt." handElectronicAuthentication,
    demo "F-PUBLIC-NAME-ELECTRONIC" "Eigenhändige elektronische Namensunterschrift ist auf dem elektronischen Dokument notariell beglaubigt." nameElectronicAuthentication,
    demo "F-PUBLIC-REPLACED" "Notarielle Beurkundung übernimmt die Funktion der öffentlichen Beglaubigung." authenticatedByNotary,
    demo "F-OPEN" "Ob die Urkunde eigenhändig unterschrieben wurde, ist offen." possibleSignature,
    demo "F-SPECIAL" "Der Schriftformmangel steht fest. Für dessen Rechtsfolge greift eine ausdrücklich festgestellte Sondernorm." specialStatute] }

end GermanLegalLean.BGB.Form
