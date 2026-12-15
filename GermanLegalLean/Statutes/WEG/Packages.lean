import GermanLegalLean.Statutes.WEG.BegruendungBegriffe
import GermanLegalLean.Statutes.WEG.BeschlussklagenFristen
import GermanLegalLean.Statutes.WEG.GrundbuchGemeinschaft
import GermanLegalLean.Statutes.WEG.RechtsverhaeltnisKosten
import GermanLegalLean.Statutes.WEG.VersammlungBeschluesse
import GermanLegalLean.Statutes.WEG.VerwalterRechnung

namespace GermanLegalLean.WEG

def pinnedNormSet : String := "weg-gii-xml-20260506174720"

def packages : List BGB.Package := [BegruendungBegriffe.package, GrundbuchGemeinschaft.package, RechtsverhaeltnisKosten.package, VersammlungBeschluesse.package, VerwalterRechnung.package, BeschlussklagenFristen.package]

end GermanLegalLean.WEG
