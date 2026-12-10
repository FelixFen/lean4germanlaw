import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.EuropeanTravelInsolvency

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev source := "bgb.651s.1.foreign-eea-establishment-with-article-17-protection"

inductive RelationshipToGermany where
  | germany
  | anotherEuropeanUnionMember
  | otherEuropeanEconomicAreaParty
  | outsideTheseStates
  | unknown | disputed
  deriving Repr

def RelationshipToGermany.qualifies : RelationshipToGermany → Guard
  | .anotherEuropeanUnionMember => fact source "Der Staat der Niederlassung ist ein anderer Mitgliedstaat der Europäischen Union" .yes
  | .otherEuropeanEconomicAreaParty => fact source "Der Staat der Niederlassung ist ein sonstiger Vertragsstaat des EWR-Abkommens" .yes
  | .germany | .outsideTheseStates => .bottom
  | .unknown => gap source "Rechtliche Einordnung dieses Staats zum Vertragsschluss als EU- oder sonstiger EWR-Staat"
  | .disputed => fact source "Einordnung dieses Staats für den maßgeblichen Zeitpunkt ist streitig" .disputed

structure Establishment where
  contract : String
  organiser : String
  site : String
  state : String
  relationship : RelationshipToGermany
  atConclusion : Datum Tick
  operatesIndependentCommercialActivity : Evidence := .unknown
  businessIsOperatedIndefinitely : Evidence := .unknown
  fromThisFixedFacility : Evidence := .unknown
  facilityRelatesToThisOrganiserAtClosing : Evidence := .unknown
  deriving Repr

def Establishment.inOtherEeaState (s : Establishment) (b : Booking) (t : Trip) : Guard := .all [
  b.withConclusion t source fun closing =>
    s.atConclusion.checked "Abschlusszeitpunkt für den Niederlassungsbefund" [source] fun established =>
      if established == closing.atTime then .top
      else gap source "Niederlassungsbefund bezieht sich auf den maßgeblichen Vertragsschluss",
  if s.contract == b.contractId && s.organiser == b.organiser then .top
  else gap source "Niederlassungsbefund betrifft genau diesen Veranstalter und Reisevertrag",
  .check "Feste Einrichtung und Staat sind konkret bezeichnet" (!s.site.isEmpty && !s.state.isEmpty),
  s.relationship.qualifies,
  fact source "Die Niederlassung ist bei diesem Vertragsschluss dem Veranstalter zugeordnet"
    s.facilityRelatesToThisOrganiserAtClosing,
  fact source "Veranstalter übt tatsächlich eine selbständige gewerbsmäßige Tätigkeit aus"
    s.operatesIndependentCommercialActivity,
  fact source "Die Tätigkeit ist auf unbestimmte Zeit angelegt" s.businessIsOperatedIndefinitely,
  fact source "Veranstalter übt die Tätigkeit tatsächlich von dieser festen Einrichtung aus"
    s.fromThisFixedFacility]

inductive AuthorityRequirement where
  | designated (identity : String)
  | noApplicableAuthority (expresslyExamined : Evidence)
  | unknown | disputed
  deriving Repr

structure ForeignSecurity where
  establishment : Establishment
  traveller : String
  provider : String
  document : String
  managingState : String
  localNormSource : String
  provedInForceFrom : Occurrence
  ended : Datum (Option Occurrence) := .unknown
  inForceAtSharedMarker : Evidence := .unknown
  meetsTheImplementingProvisionsOfThatState : Evidence := .unknown
  actuallyProtectsThisTravellerAndTrip : Evidence := .unknown
  authority : AuthorityRequirement := .unknown
  deriving Repr

def ForeignSecurity.inForceAt (s : ForeignSecurity) (b : Booking) (t : Trip) (reference : Tick) : Guard :=
  let actualOperation := if s.provedInForceFrom.atTime == reference then
      fact source "Sicherheit bestand bei gleicher Zeitmarke schon im konkret geprüften Vorgang" s.inForceAtSharedMarker
    else .check "Die Sicherheit wurde vor dem maßgeblichen Ereignis tatsächlich geleistet"
      (s.provedInForceFrom.atTime < reference)
  .all [
    s.establishment.inOtherEeaState b t,
    .check "Geprüfte Sicherungsleistung ist zugeordnet und Bewertungszeitpunkt bereits erreicht"
      (s.traveller == t.traveller && reference ≤ t.asOf && !s.document.isEmpty && !s.provider.isEmpty &&
        !s.provedInForceFrom.name.isEmpty),
    .check "Bezeichnete Umsetzungsvorschriften betreffen genau den Staat der Niederlassung"
      (s.managingState == s.establishment.state && !s.localNormSource.isEmpty),
    s.provedInForceFrom.observed t.asOf "Tatsächlich geleistete Sicherheit für den Reisenden" [source],actualOperation,
    s.ended.checked "Geprüftes Ende der Sicherheit oder belegte Fortdauer über den Vorgang" [source] fun
      | none => .top
      | some ending =>
        if ending.atTime < s.provedInForceFrom.atTime || ending.name == s.provedInForceFrom.name then
          fact source "Beginn und Ende derselben Sicherheit widersprechen sich" .disputed
        else .all [
          .check "Beleg der Beendigung ist identifiziert" !ending.name.isEmpty,
          fact source "Das festgestellte Ende ist der bezeichneten Sicherheit zugeordnet" ending.established,
          if ending.atTime == reference then
            fact source "Bei gleicher Zeitmarke bestand die Sicherheit für den konkreten Vorgang noch" s.inForceAtSharedMarker
          else .check "Die Sicherheit war beim maßgeblichen Ereignis noch nicht beendet" (reference < ending.atTime)],
    fact source ("Die geleistete Sicherheit entspricht der behördlich oder rechtlich zugeordneten Umsetzung von Art. 17 in " ++ s.localNormSource)
      s.meetsTheImplementingProvisionsOfThatState,
    fact source "Der Reisende ist für diese konkrete Pauschalreise wirksam abgesichert" s.actuallyProtectsThisTravellerAndTrip]

end GermanLegalLean.BGB.EuropeanTravelInsolvency
