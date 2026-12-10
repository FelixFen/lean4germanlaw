import GermanLegalLean.Statutes.BGB.DivorceDwelling

namespace GermanLegalLean.BGB.DivorceHousehold

open FamilySupport
open DivorceDwelling (Request RequestKey Balance)
open KinshipAndParentage (Event)

abbrev useSource := "bgb.1568b.1.1.dividing-common-household-goods-claim-for-transfer-of-use"
abbrev ownershipSource := "bgb.1568b.1.1.dividing-common-household-goods-claim-for-transfer-of-title"
abbrev jointlyOwnedSource := "bgb.1568b.2.1.acquisitions-for-the-joint-household-are-treated-as-common-for-division"
abbrev soleSource := "bgb.1568b.2.1.confirmed-sole-ownership-defeats-the-division-specific-fiction"
abbrev paymentSource := "bgb.1568b.3.1.spouse-actually-transferring-title-may-claim-appropriate-compensation"

structure Good where
  subject : RequestKey
  wasHouseholdGoodForThisSpousalHousehold : Evidence := .unknown
  deriving Repr

def Good.inScope (g : Good) (r : Request) (source : String) : Guard :=
  if g.subject != r.key then gap source "Der betreffende Haushaltsgegenstand und dieselben Personen sind der Scheidung zugeordnet"
  else .all [r.bound source,
    fact source "Der konkret bezeichnete Gegenstand ist für die geregelte Verteilung rechtlich Haushaltsgegenstand"
      g.wasHouseholdGoodForThisSpousalHousehold]

structure Purchase where
  subject : RequestKey
  tookPlace : Event
  marriedAtThisSpecificAcquisition : Evidence := .unknown
  acquiredForThisJointHousehold : Evidence := .unknown
  deriving Repr

def Purchase.qualifies (a : Purchase) (r : Request) : Guard :=
  if a.subject != r.key then gap jointlyOwnedSource "Der Anschaffungsbeleg gehört zu demselben Gegenstand und zur konkreten Ehe"
  else .all [
    a.tookPlace.byCutoff jointlyOwnedSource "Der konkret bezeichnete Gegenstand wurde tatsächlich angeschafft"
      r.divorce.examinedAt,
    (match a.tookPlace.time with
     | some date => r.atTime date jointlyOwnedSource
     | none => gap jointlyOwnedSource "Der Zeitpunkt der konkreten Anschaffung gehört zum geprüften Zeitraum"),
    fact jointlyOwnedSource "Die bezeichnete Ehe bestand rechtlich bei genau dieser Anschaffung"
      a.marriedAtThisSpecificAcquisition,
    fact jointlyOwnedSource "Der Gegenstand wurde für den gemeinsamen Haushalt dieser Ehegatten angeschafft"
      a.acquiredForThisJointHousehold]

inductive TitleClassification where
  | bothSpouses (established : Evidence)
  | oneSpouse (owner : String) (provedSoleTitle : Evidence)
  | thirdParty (owner : String) (provedIncompatibleTitle : Evidence)
  | completelyExaminedWithoutEstablishedSoleSpousalTitle (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure TitleAtReview where
  subject : RequestKey
  reviewedAt : Tick
  position : TitleClassification
  deriving Repr

def TitleAtReview.bound (a : TitleAtReview) (r : Request) : Bool :=
  a.subject == r.key && a.reviewedAt == r.divorce.examinedAt

def TitleAtReview.actualCommon (a : TitleAtReview) (r : Request) : Guard :=
  if !a.bound r then gap ownershipSource "Die Eigentumsprüfung betrifft denselben Haushaltsgegenstand und die maßgebliche Verteilungsprüfung"
  else match a.position with
  | .bothSpouses value => fact ownershipSource "Gemeinschaftliches Eigentum genau beider Ehegatten ist rechtlich nachgewiesen" value
  | .oneSpouse owner value =>
    if r.key.marriage.contains owner && value == .yes then .bottom
    else fact ownershipSource "Tatsächliches gemeinsames Eigentum beider Ehegatten ist geprüft"
      (if value == .disputed then .disputed else .unknown)
  | .thirdParty person value =>
    if !person.isEmpty && !r.key.marriage.contains person && value == .yes then .bottom
    else fact ownershipSource "Das Eigentum einer dritten Person und das gemeinschaftliche Eigentum sind abgegrenzt"
      (if value == .disputed then .disputed else .unknown)
  | .completelyExaminedWithoutEstablishedSoleSpousalTitle _ | .unknown =>
    gap ownershipSource "Tatsächliches gemeinschaftliches Eigentum der Ehegatten ist belegt"
  | .disputed => fact ownershipSource "Das Eigentum am konkret bezeichneten Gegenstand ist streitig" .disputed

def TitleAtReview.provedSoleSpouse (a : TitleAtReview) (r : Request) : Guard :=
  if !a.bound r then gap soleSource "Die Alleineigentumsprüfung gilt für denselben Gegenstand, dieselbe Ehe und den Verteilungszeitpunkt"
  else match a.position with
  | .oneSpouse owner declared =>
    if r.key.marriage.contains owner then
      fact soleSource "Das Alleineigentum des konkret bezeichneten Ehegatten steht fest" declared
    else gap soleSource "Das Alleineigentum wird einem der beiden Ehegatten zugeordnet"
  | .bothSpouses .yes => .bottom
  | .completelyExaminedWithoutEstablishedSoleSpousalTitle .yes => .bottom
  | .disputed | .bothSpouses .disputed | .completelyExaminedWithoutEstablishedSoleSpousalTitle .disputed =>
    fact soleSource "Das Alleineigentum eines Ehegatten ist streitig" .disputed
  | _ => gap soleSource "Es ist geklärt, ob das Alleineigentum eines Ehegatten hier rechtlich feststeht"

def TitleAtReview.acceptsDivisionFiction (a : TitleAtReview) (r : Request) : Guard :=
  if !a.bound r then gap jointlyOwnedSource "Die Eigentumsakte gilt für genau diese gesetzliche Verteilung"
  else match a.position with
  | .thirdParty person evidence =>
    if person.isEmpty || r.key.marriage.contains person then
      gap jointlyOwnedSource "Rechte einer von beiden Ehegatten verschiedenen Person sind geprüft"
    else if evidence == .yes then .bottom
    else fact jointlyOwnedSource "Ein die gesetzliche Verteilung ausschließendes Dritt-Eigentum ist abgegrenzt"
      (if evidence == .disputed then .disputed else .unknown)
  | _ => .deny (a.provedSoleSpouse r)

structure Division where
  request : Request
  good : Good
  interests : Balance
  title : TitleAtReview
  purchase : Option Purchase := none
  deriving Repr

def Division.fiction (d : Division) : Guard := .all [
  d.good.inScope d.request jointlyOwnedSource,d.title.acceptsDivisionFiction d.request,
  match d.purchase with
  | some x => x.qualifies d.request
  | none => gap jointlyOwnedSource "Die Anschaffung gerade dieses Gegenstands während der Ehe für den gemeinsamen Haushalt ist belegt"]

def Division.eligibleTitle (d : Division) : Guard :=
  .any [d.title.actualCommon d.request,d.fiction]

def Division.claims (d : Division) : Guard := .all [
  d.good.inScope d.request useSource,d.interests.justifies d.request useSource,d.eligibleTitle]

def Division.rules (d : Division) : List (Branch String) :=
  let object := d.request.key.object
  let time := some d.request.divorce.examinedAt
  [emit "divorce-household-good-sole-ownership-excludes-division-fiction" object
      "Das feststehende Alleineigentum eines Ehegatten schließt bei der Verteilung die Behandlung als gemeinsames Eigentum aus."
      [soleSource] (.all [d.good.inScope d.request soleSource,d.title.provedSoleSpouse d.request]) time,
   emit "divorce-household-good-treated-as-common-only-for-distribution" object
      "Der während der Ehe für den gemeinsamen Haushalt angeschaffte Gegenstand gilt für die gesetzliche Verteilung als gemeinsames Eigentum."
      [jointlyOwnedSource,soleSource] d.fiction time,
   emit "divorce-spouse-claim-for-delivery-of-household-good" object
      "Der Ehegatte kann vom anderen die Überlassung dieses Haushaltsgegenstands anlässlich der Scheidung verlangen."
      [useSource,jointlyOwnedSource,soleSource] d.claims time,
   emit "divorce-spouse-claim-to-own-household-good" object
      "Der Ehegatte kann vom anderen die Übereignung dieses Haushaltsgegenstands anlässlich der Scheidung verlangen."
      [ownershipSource,jointlyOwnedSource,soleSource] d.claims time]

structure Implementation where
  subject : RequestKey
  allocation : String
  transferor : String
  recipient : String
  useActuallyDelivered : Event
  titleActuallyTransferred : Event
  actsLegallyApplyToThisAllocationUnderSubdivision1 : Evidence := .unknown
  transferorHadTitleOfThisGoodImmediatelyBefore : Evidence := .unknown
  legalRequirementsForSpecificConveyanceSatisfied : Evidence := .unknown
  deriving Repr

def Implementation.bound (a : Implementation) (d : Division) (source : String) : Guard :=
  if a.subject != d.request.key then gap source "Der Vollzug gehört zur konkreten Verteilung zwischen den bezeichneten Ehegatten"
  else .all [
    d.good.inScope d.request source,.check "Die rechtlich maßgebliche Verteilung ist identifiziert" !a.allocation.isEmpty,
    .check "Gebende und übernehmende Eheperson des vollzogenen Vorgangs stimmen mit der konkret geprüften Verteilungsrichtung überein"
      (a.transferor == d.request.key.other && a.recipient == d.request.key.asks),
    fact source "Der Vorgang ist die konkret einschlägige Verteilung nach § 1568b Absatz 1"
      a.actsLegallyApplyToThisAllocationUnderSubdivision1]

def Implementation.delivered (a : Implementation) (d : Division) : Guard := .all [
  a.bound d useSource,
  a.useActuallyDelivered.byCutoff useSource "Die übernehmende Eheperson hat die Nutzung des konkret zugewiesenen Gegenstands tatsächlich erhalten"
    d.request.divorce.examinedAt,
  match a.useActuallyDelivered.time with
  | some date => d.request.atTime date useSource
  | none => gap useSource "Zeitpunkt der tatsächlichen Nutzungsüberlassung"]

def Implementation.conveyed (a : Implementation) (d : Division) : Guard := .all [
  a.bound d ownershipSource,
  a.titleActuallyTransferred.byCutoff ownershipSource "Die Eigentumsposition am konkreten Gegenstand wurde tatsächlich übertragen"
    d.request.divorce.examinedAt,
  (match a.titleActuallyTransferred.time with
   | some date => d.request.atTime date ownershipSource
   | none => gap ownershipSource "Zeitpunkt der tatsächlichen Übereignung"),
  fact ownershipSource "Der übertragende Ehegatte hatte unmittelbar zuvor gerade die zu übereignende Eigentumsposition"
    a.transferorHadTitleOfThisGoodImmediatelyBefore,
  fact ownershipSource "Die für diesen Übertragungsvorgang erforderlichen dinglichen beziehungsweise gerichtlichen Voraussetzungen sind festgestellt"
    a.legalRequirementsForSpecificConveyanceSatisfied]

def Implementation.rules (a : Implementation) (d : Division) : List (Branch String) :=
  let object := d.request.key.object
  [emit "divorce-household-good-delivered" object "Die Nutzung an dem konkret zugewiesenen Haushaltsgegenstand ist tatsächlich überlassen."
      [useSource] (a.delivered d) a.useActuallyDelivered.time,
   emit "divorce-household-good-title-actually-conveyed" object "Die konkrete Eigentumsposition an diesem Haushaltsgegenstand ist wirksam übertragen."
      [ownershipSource] (a.conveyed d) a.titleActuallyTransferred.time]

structure AmountFinding where
  subject : RequestKey
  allocation : String
  transferTime : Tick
  assessedAt : Tick
  cents : Nat
  appropriateCompensationForThisTransfer : Evidence := .unknown
  deriving Repr

def AmountFinding.quantified (v : AmountFinding) (a : Implementation) (d : Division) : Guard :=
  if v.subject != a.subject || v.allocation != a.allocation || a.titleActuallyTransferred.time != some v.transferTime ||
      v.assessedAt != d.request.divorce.examinedAt then
    gap paymentSource "Die bezifferte Höhe ist derselben Übertragung und dem genauen Bewertungszeitpunkt zugeordnet"
  else fact paymentSource "Der bezifferte Geldbetrag ist als angemessener Ausgleich für genau diese Eigentumsübertragung bewertet"
    v.appropriateCompensationForThisTransfer

structure Compensation where
  act : Implementation
  amount : Option AmountFinding := none
  deriving Repr

def Compensation.owed (v : Compensation) (d : Division) : Guard := v.act.conveyed d

def Compensation.quantified (v : Compensation) (d : Division) : Guard := .all [v.owed d,
  match v.amount with
  | some a => a.quantified v.act d
  | none => gap paymentSource "Die Höhe des angemessenen Geldausgleichs ist konkret ermittelt"]

def Compensation.rules (v : Compensation) (d : Division) : List (Branch String) :=
  let k := d.request.key
  let amount := v.amount.map (·.cents)
  let result := match amount with
    | some a => s!"Der rechtlich beurteilte Ausgleich für die bezeichnete Eigentumsübertragung beträgt {a} Cent."
    | none => "Der angemessene Geldbetrag für die Eigentumsübertragung steht fest."
  [emit "divorce-transferring-spouse-claim-for-household-goods-compensation" k.object
      s!"{v.act.transferor} kann wegen der tatsächlichen Eigentumsübertragung einen angemessenen Geldausgleich verlangen."
      [paymentSource,ownershipSource] (v.owed d) v.act.titleActuallyTransferred.time,
   emit "divorce-household-goods-quantified-compensatory-payment" k.object result [paymentSource,ownershipSource]
      (v.quantified d) (some d.request.divorce.examinedAt)]

end GermanLegalLean.BGB.DivorceHousehold
