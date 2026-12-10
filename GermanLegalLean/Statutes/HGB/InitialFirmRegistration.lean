import GermanLegalLean.Statutes.HGB.CommercialFirm
import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.InitialFirmRegistration

abbrev dutySource := "hgb.29.1.merchant-must-apply-for-registration"
abbrev courtSource := "hgb.29.1.register-court-for-the-establishment"
abbrev firmSource := "hgb.29.1.application-states-the-firm"
abbrev placeSource := "hgb.29.1.application-states-the-place"
abbrev addressSource := "hgb.29.1.application-states-the-domestic-business-address"

structure Establishment where
  place : String
  address : String
  competentCourt : String
  domesticAddress : Evidence
  deriving Repr

structure InitialRegistration where
  firm : CommercialFirm.Assessment
  establishment : Establishment
  deriving Repr

def InitialRegistration.duty (r : InitialRegistration) : Guard := .all [
  r.firm.operation.identityScope dutySource,
  r.firm.merchantBasis.establishes r.firm.operation dutySource]

structure Filing where
  business : CommercialBusiness.Business
  court : String
  firm : String
  place : String
  address : String
  application : CommercialRegisterFiling.RegisterApplication
  deriving Repr

def Filing.relatesTo (f : Filing) (r : InitialRegistration) : Guard :=
  .check "Die Anmeldung betrifft genau diesen Kaufmann und dieses Handelsgeschäft"
    (f.business == r.firm.operation.business)

def Filing.correctCourt (f : Filing) (r : InitialRegistration) : Guard := .all [
  f.relatesTo r,
  .check "Das Empfangsgericht ist für den Bezirk der Handelsniederlassung zuständig"
    (!r.establishment.competentCourt.isEmpty && f.court == r.establishment.competentCourt &&
      f.application.filing.register.collection.keeper == f.court)]

def Filing.correctFirm (f : Filing) (r : InitialRegistration) : Guard := .all [
  f.relatesTo r,
  r.firm.recognizedName firmSource,
  .check "Die Firma des Kaufmanns ist in der Anmeldung angegeben" (f.firm == r.firm.name)]

def Filing.correctPlace (f : Filing) (r : InitialRegistration) : Guard := .all [
  f.relatesTo r,
  .check "Die Anmeldung bezeichnet den Ort der Handelsniederlassung"
    (!r.establishment.place.isEmpty && f.place == r.establishment.place)]

def Filing.correctAddress (f : Filing) (r : InitialRegistration) : Guard := .all [
  f.relatesTo r,
  .check "Die Anmeldung gibt die konkrete Geschäftsanschrift der Handelsniederlassung an"
    (!r.establishment.address.isEmpty && f.address == r.establishment.address),
  .fact "Die Geschäftsanschrift liegt im Inland" r.establishment.domesticAddress [addressSource]]

def Filing.fulfilled (f : Filing) (r : InitialRegistration) : Guard :=
  let operation := r.firm.operation
  let assessment : CompanyRegister.Assessment :=
    ⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩
  .all [
    r.duty,
    f.correctCourt r, f.correctFirm r, f.correctPlace r, f.correctAddress r,
    f.application.authenticatedReceiptAt assessment r.establishment.competentCourt]

end GermanLegalLean.HGB.InitialFirmRegistration
