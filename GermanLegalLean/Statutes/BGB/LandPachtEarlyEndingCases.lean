import GermanLegalLean.Statutes.BGB.LandPachtEarlyEnding

namespace GermanLegalLean.BGB.LandPachtEarlyEndingCases

open LandPachtEarlyEnding
open LandPachtUseChanges (LandMatter)
open LandPachtUseChanges.Examples (link openBy)
open PachtContracts.Examples (day parcel review)
open AvoidanceGrounds (Moment)

private def farm := link "Anordnungen zur Landpacht H26"
private def endedFarm : LandMatter :=
  link farm.matter.subject {review with interval.ended := some (day 12)}
private def earlierWholeEnd : LandMatter :=
  link farm.matter.subject {review with interval.ended := some (day 11)}
private def right : ExtraordinaryRight :=
  ⟨farm.matter,parcel.landlord,.occurred (day 6),"gesondert geprüfte Kündigung mit gesetzlicher Frist",.yes,.unknown,.yes⟩
private def extension : ChangeRecord := ⟨farm.matter,.occurred (day 9),.extension,.yes⟩
private def courtName := "Landwirtschaftsgericht Wiesenstadt"
private def court : AgriculturalCourt := ⟨farm.matter,courtName,.yes⟩
private def endRecord : EndRecord := ⟨farm.matter,.occurred (day 12),.yes,.premature (day 25) .yes,.unknown⟩
private def partialEnd : EndRecord := {endRecord with extent := .part "Teilfläche Nord A" .yes}
private def part : PartialContinuation := ⟨farm.matter,"Teilfläche Süd B",.occurred (day 11),.yes⟩
private def file (byParty what : String) (when : Moment) (previousOrder : Option String := none) : Filing :=
  ⟨⟨farm.matter,byParty,courtName,.occurred when,.yes⟩,what,.yes,.yes,previousOrder⟩

private def adjustment := "Abrechnung für den aufgegebenen Nordacker"
private def request := file parcel.tenant adjustment (day 13)
private def report : Order := ⟨court,.windingUp endRecord request adjustment,"Beschluss A6",
  "Abrechnung gezahlter Bodenverbesserungskosten",.occurred (day 16),.yes,.yes,.unknown,.unknown⟩
private def partialReport : Order := {report with proposed := .windingUp partialEnd request adjustment}
private def rentOrder : Order := ⟨court,.partRent part (.found 48500) "jährlich","Beschluss A7",
  "Jahrespacht Teilfläche Süd B",.occurred (day 15),.yes,.yes,.unknown,.unknown⟩
private def contentDispute : ContentDispute :=
  ⟨court,report.clause,file parcel.landlord report.clause (day 17) (some report.identifier),.yes,.unknown⟩
private def noIssuedOrder : Order := {rentOrder with issued := .unknown,legallyBindsTheseParties := .unknown}

set_option maxRecDepth 16000
set_option maxHeartbeats 26000000

theorem the_established_extraordinary_right_survives_extension_and_change_for_its_holder :
    (right.preserved farm extension).established ∧
    (right.preserved farm {extension with kind := .modification}).established ∧
    (right.preserved farm {extension with kind := .newContract}).established false ∧
    ({right with legallyExistedAt := .occurred (day 1)}.preserved farm extension).established false ∧
    (right.preserved farm {extension with change := .occurred (day 1)}).established false ∧
    ({right with extraordinaryWithStatutoryPeriod := .no}.preserved farm extension).established false ∧
    openBy ({right with legallyExistedAt := .occurred (day 9)}.preserved farm extension) ∧
    ({right with legallyExistedAt := .occurred (day 9),previouslyExistedIfSharedTime := .yes}.preserved farm extension).established := by decide

theorem winding_up_depends_on_actual_early_or_partial_end_and_a_party_application :
    (windingUpAvailable endedFarm endRecord court request adjustment).established ∧
    (windingUpAvailable farm partialEnd court request adjustment).established ∧
    openBy (windingUpAvailable earlierWholeEnd partialEnd court request adjustment) ∧
    openBy (windingUpAvailable farm endRecord court request adjustment) ∧
    (windingUpAvailable endedFarm {endRecord with extent := .ordinaryWhole} court request adjustment).established false ∧
    (windingUpAvailable endedFarm endRecord court (file "Fremde Person" adjustment (day 13)) adjustment).established false ∧
    (windingUpAvailable endedFarm endRecord court (file parcel.tenant adjustment (day 1)) adjustment).established false ∧
    openBy (windingUpAvailable endedFarm endRecord {court with responsibleForThisMatter := .unknown} request adjustment) := by decide

theorem the_court_permission_and_an_actual_rent_order_are_separate :
    (partRentAvailable farm part court).established ∧
    (partRentAvailable farm {part with legallyContinuesOnlyThisPart := .no} court).established false ∧
    (rentOrder.bindingPartRent farm).2 = some 48500 ∧
    openBy (noIssuedOrder.bindingPartRent farm).1 ∧ (noIssuedOrder.bindingPartRent farm).2 = none ∧
    ({rentOrder with issued := .occurred (day 8)}.bindingPartRent farm).2 = none := by decide

theorem contractual_content_requires_an_actual_effective_order_on_its_own_application :
    (report.becomesContent endedFarm).established ∧
    (partialReport.becomesContent farm).established ∧
    ({report with proposed := .windingUp endRecord (file parcel.tenant adjustment (day 8)) adjustment}.becomesContent endedFarm).established ∧
    ({report with legallyBindsTheseParties := .no}.becomesContent endedFarm).established false ∧
    ({report with issued := .occurred (day 11)}.becomesContent endedFarm).established false ∧
    openBy ({report with issued := .occurred (day 13)}.becomesContent endedFarm) ∧
    ({report with issued := .occurred (day 13),applicationPrecedesOrderIfSharedTime := .yes}.becomesContent endedFarm).established := by decide

theorem a_party_application_to_decide_a_dispute_needs_the_same_clause :
    (contentDispute.courtDecides report endedFarm).established ∧
    (contentDispute.courtDecides {report with identifier := "Fremder Beschluss B6"} endedFarm).established false ∧
    openBy ({contentDispute with application.alreadyIssuedOrder := none}.courtDecides report endedFarm) ∧
    ({contentDispute with contestedClause := "Fremde Preisabrede"}.courtDecides report endedFarm).established false ∧
    ({contentDispute with aboutThisContractContent := .no}.courtDecides report endedFarm).established false ∧
    openBy ({contentDispute with aboutThisContractContent := .unknown}.courtDecides report endedFarm) ∧
    ({contentDispute with application := file parcel.landlord report.clause (day 15) (some report.identifier)}.courtDecides report endedFarm).established false := by decide

private def prefixId := "land-pacht-early-ending-"
private def finding (id outcome source : String) (f : LandMatter) (g : Guard) : Branch String :=
  ⟨prefixId ++ id,[source],f.lease.ref.label,outcome,g,none⟩

private def preservationCase (id description : String) (e : ExtraordinaryRight) (change : ChangeRecord) : PackageCase :=
  ⟨prefixId ++ id,description,[
    finding "preserved" "Das vorhandene außerordentliche Kündigungsrecht mit gesetzlicher Frist steht der Pachtpartei trotz des erfassten Änderungsereignisses weiter zu."
      preservationSource farm (e.preserved farm change)],farm.lease.asOf.tick?,[],[]⟩

private def windingCase (id description : String) (f : LandMatter) (ending : EndRecord)
    (order : Order) (application : Filing) (d : ContentDispute := contentDispute) : PackageCase :=
  ⟨prefixId ++ id,description,[
    finding "winding-up-enabled" "Das zuständige Landwirtschaftsgericht kann auf den zugeordneten Antrag Anordnungen zur Abwicklung treffen."
      windingUpSource f (windingUpAvailable f ending order.court application adjustment),
    finding "winding-up-clause" ("Die Anordnung gilt zwischen den Vertragsparteien als Vertragsinhalt. Inhalt ist " ++ order.clause ++ ".")
      contractContentSource f (order.becomesContent f),
    finding "dispute" "Über den Streit zur konkret angeordneten Klausel entscheidet auf Antrag das Landwirtschaftsgericht."
      disputeSource f (d.courtDecides order f)
  ],f.lease.asOf.tick?,[],[]⟩

private def rentCase (id description : String) (p : PartialContinuation) (order : Order) : PackageCase :=
  let (confirmed,amount) := order.bindingPartRent farm
  ⟨prefixId ++ id,description,[
    finding "rent-for-continued-part" ("Das Landwirtschaftsgericht kann die Pacht für den Verlängerungsteil bestimmen. Teil ist " ++ p.part ++ ".")
      partRentSource farm (partRentAvailable farm p order.court),
    finding "actual-rent"
      (amount.elim "Für die fortgesetzte Fläche ist noch kein bindender Betrag belegt."
        (fun value => s!"Die tatsächliche Anordnung gilt als vertragliche Jahrespacht von {value} Cent für den fortgesetzten Teil."))
      contractContentSource farm confirmed
  ],farm.lease.asOf.tick?,[],[]⟩

def package : Package := ⟨"land-pacht-early-ending","Vorzeitige und teilweise Beendigung der Landpacht nach § 595a BGB",[
  preservationCase "extension" "Die Partei hatte das ausdrücklich beurteilte außerordentliche Kündigungsrecht mit gesetzlicher Frist schon vor der Verlängerung." right extension,
  preservationCase "change" "Der bestehende Landpachtvertrag wurde inhaltlich geändert." right {extension with kind := .modification},
  preservationCase "new" "Die Parteien schlossen ausdrücklich einen rechtlich selbstständigen neuen Pachtvertrag." right {extension with kind := .newContract},
  preservationCase "time-open" "Kündigungsbefugnis und Änderung haben dieselbe Zeitmarke. Die Reihenfolge bleibt offen."
    {right with legallyExistedAt := .occurred (day 9)} extension,
  windingCase "early-ending" "Die Landpacht endete vor dem vereinbarten Termin. Der Pächter stellte den hinreichend bestimmten Abwicklungsantrag. Das Gericht erließ eine wirksame Anordnung."
    endedFarm endRecord report request,
  windingCase "partial-ending" "Der Landpachtvertrag wurde nur im Nordteil wirksam beendet. Die Anordnung bezieht sich auf genau diese Teilfläche."
    farm partialEnd partialReport request,
  windingCase "inconsistent-overall-end" "Ein früheres Ende des gesamten Pachtvertrags ist belegt. Eine zweite Akte behauptet anschließend die getrennte Beendigung des Nordteils."
    earlierWholeEnd partialEnd partialReport request,
  windingCase "filed-before-contract" "Der Antrag wird einer späteren Vertragspartei zugeschrieben. Zum Antragszeitpunkt war der Pachtvertrag noch nicht geschlossen."
    endedFarm endRecord {report with issued := .unknown} (file parcel.tenant adjustment (day 1)),
  windingCase "unrelated-applicant" "Eine fremde Person beantragt die Abwicklung. Eine entsprechende Anordnung ist nicht ergangen."
    endedFarm endRecord {report with issued := .unknown} (file "Fremde Person" adjustment (day 13)),
  windingCase "before-order" "Das Gericht ist für die Abwicklung zuständig und der Antrag ist gestellt. Die konkrete Anordnung ist zeitlich noch nicht belegt."
    endedFarm endRecord {report with issued := .unknown} request,
  windingCase "different-dispute" "Die Abwicklungsanordnung ist ergangen. Der neue Antrag betrifft eine andere Preisabrede."
    endedFarm endRecord report request {contentDispute with contestedClause := "Fremde Preisabrede"},
  windingCase "same-caption-wrong-order" "Eine andere gerichtliche Anordnung trägt dieselbe Klauselbezeichnung. Der Streit betrifft den ursprünglich bezeichneten Beschluss."
    endedFarm endRecord {report with identifier := "Beschluss B23"} request,
  windingCase "unrecorded-order-id" "Der Antrag bezeichnet den streitigen Klauselinhalt. Die Zuordnung zum konkreten gerichtlichen Beschluss fehlt in der Akte."
    endedFarm endRecord report request {contentDispute with application.alreadyIssuedOrder := none},
  rentCase "partial-rent" "Die Verlängerung ist auf die Teilfläche Süd B beschränkt. Das Gericht setzte für sie wirksam 485 Euro im Jahr fest." part rentOrder,
  rentCase "full-extension" "Die Parteien belegen eine Verlängerung für die gesamte Pachtsache. Eine Teilfestsetzung ist nicht belegt."
    {part with legallyContinuesOnlyThisPart := .no} {rentOrder with proposed := .partRent {part with legallyContinuesOnlyThisPart := .no} .unknown "jährlich"},
  rentCase "amount-open" "Für die Fortsetzung des Südteils ist die gerichtliche Befugnis belegt. Die konkrete ausstehende Festsetzung ist offen."
    part noIssuedOrder
]⟩

end GermanLegalLean.BGB.LandPachtEarlyEndingCases
