import GermanLegalLean.Statutes.HGB.CommercialFirm
import GermanLegalLean.Statutes.BGB.Representation

namespace GermanLegalLean.HGB.ProcurationGrant

open BGB.AvoidanceGrounds (Observation)

abbrev grantorSource := "hgb.48.1.1.only-owner-or-statutory-representative"
abbrev expressSource := "hgb.48.1.1.express-grant-required"
abbrev collectiveSource := "hgb.48.2.1.collective-grant-to-multiple-persons"

inductive Grantor where
  | owner (person : String)
  | statutoryRepresentative (person represented : String) (authorisedForGrant : Evidence)
  | contractualRepresentative
  | unresolved
  deriving Repr

def Grantor.authorised (g : Grantor) (business : CommercialBusiness.Business) : Guard :=
  match g with
  | .owner person => .check "Die Erklärung stammt vom Inhaber des Handelsgeschäfts"
    (!person.isEmpty && person == business.operator)
  | .statutoryRepresentative person represented authorisedForGrant => .all [
    .check "Die gesetzliche Vertretung betrifft den konkreten Inhaber"
      (!person.isEmpty && represented == business.operator),
    .fact "Die gesetzliche Vertretungsbefugnis umfasst genau diese Erteilung der Prokura" authorisedForGrant [grantorSource]]
  | .contractualRepresentative => .bottom
  | .unresolved => .fact "Inhaberschaft oder gesetzliche Vertretungsbefugnis des Erteilenden ist ungeklärt"
    .unknown [grantorSource]

inductive DeclarationContent where
  | expresslyGrantsProcuration
  | tacitConduct
  | registerEntryAlone
  | ordinaryCommercialAuthority
  | unresolved
  deriving Repr

def DeclarationContent.express : DeclarationContent → Guard
  | .expresslyGrantsProcuration => .top
  | .tacitConduct | .registerEntryAlone | .ordinaryCommercialAuthority => .bottom
  | .unresolved => .fact "Der Inhalt als ausdrückliche Prokuraerteilung ist ungeklärt" .unknown [expressSource]

inductive GrantMode where
  | individual (person : String)
  | collective (persons : List String)
  | unresolved
  deriving Repr

def GrantMode.valid (mode : GrantMode) (owner : String) : Guard :=
  let eligible := fun person : String => !person.isEmpty && person != owner
  match mode with
  | .individual person => .check "Der einzeln bestellte Prokurist ist bestimmt und vom Inhaber verschieden" (eligible person)
  | .collective persons =>
    .check "Mehrere verschiedene bestimmte Personen werden gemeinschaftlich bestellt"
      (persons.length >= 2 && persons.eraseDups.length == persons.length && persons.all eligible)
  | .unresolved => .fact "Adressierte Person oder Personengruppe der Prokuraerteilung ist ungeklärt" .unknown [collectiveSource]

structure Grant where
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  grantor : Grantor
  content : DeclarationContent
  recipient : BGB.Representation.Recipient
  received : Observation
  mode : GrantMode
  authorisedRecipients : Evidence
  deriving Repr

def Grant.mayGrant (g : Grant) : Guard := .all [
  g.operation.identityScope grantorSource,
  g.merchantBasis.establishes g.operation grantorSource,
  g.grantor.authorised g.operation.business]

def Grant.expresslyCommunicated (g : Grant) : Guard := .all [
  g.content.express,
  BGB.Representation.permissibleRecipient expressSource g.recipient,
  g.received.seen g.operation.atTime "Die ausdrückliche Erteilung ist dem einschlägigen Empfänger zugegangen" [expressSource]]

def Grant.effective (g : Grant) : Guard := .all [
  g.mayGrant, g.expresslyCommunicated,
  g.mode.valid g.operation.business.operator,
  .fact "Die bezeichneten Personen sind als Prokuristen bestellbar" g.authorisedRecipients [expressSource]]

def Grant.collectivelyGranted (g : Grant) : Guard := .all [
  g.effective,
  match g.mode with
  | .collective _ => .top
  | .individual _ => .bottom
  | .unresolved => .fact "Gemeinschaftliche Erteilung ist festgestellt" .unknown [collectiveSource]]

def Grant.appointsIndividually (g : Grant) (person : String) : Guard := .all [
  g.effective,
  match g.mode with
  | .individual appointed => .check "Die Einzelprokura wurde dieser Person erteilt" (appointed == person)
  | .collective _ => .bottom
  | .unresolved => .fact "Einzelprokura gerade dieser Person ist festgestellt" .unknown [collectiveSource]]

end GermanLegalLean.HGB.ProcurationGrant
