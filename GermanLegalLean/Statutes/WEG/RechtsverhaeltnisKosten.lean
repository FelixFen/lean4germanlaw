import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.RechtsverhaeltnisKosten

open BGB (Branch Package PackageCase)

abbrev abweichendeVereinbarungenSource := "weg.10.1.abweichende-vereinbarungen"
abbrev wirkungGegenSondernachfolgerSource := "weg.10.3.wirkung-gegen-sondernachfolger"
abbrev keineAufhebungSource := "weg.11.1.keine-aufhebung-der-gemeinschaft"
abbrev pfaendungAusgeschlossenSource := "weg.11.2.pfaendungsrecht-ausgeschlossen"
abbrev veraeusserungsbeschraenkungSource := "weg.12.1.veraeusserungsbeschraenkung-als-inhalt"
abbrev zustimmungWichtigerGrundSource := "weg.12.2.zustimmung-nur-aus-wichtigem-grund-versagen"
abbrev unwirksamkeitOhneZustimmungSource := "weg.12.3.unwirksamkeit-ohne-zustimmung"
abbrev rechteSondereigentumSource := "weg.13.1.rechte-aus-dem-sondereigentum"
abbrev pflichtenGemeinschaftSource := "weg.14.1.pflichten-gegenueber-der-gemeinschaft"
abbrev duldungDritterErhaltungSource := "weg.15.1.duldung-dritter-erhaltung"
abbrev massnahmenDreiMonateSource := "weg.15.1.massnahmen-drei-monate-textform"
abbrev kostenNachAnteilSource := "weg.16.2.kosten-nach-anteil"
abbrev abweichendeKostenverteilungSource := "weg.16.2.abweichende-kostenverteilung"
abbrev entziehungSchwereVerletzungSource := "weg.17.1.veraeusserung-bei-schwerer-pflichtverletzung"
abbrev wiederholtGroeblichSource := "weg.17.2.wiederholt-groeblich-trotz-abmahnung"

private def fact (source label : String) (value : Evidence) : Guard := Guard.fact label value [source]

/-! ## § 10 Vereinbarungen und Wirkung gegen Sondernachfolger -/

structure Vereinbarung where
  subject : String
  abweichendeVereinbarung : Evidence := .unknown
  ausdruecklichEntgegenstehend : Evidence := .unknown
  geregelteArtFestgestellt : Evidence := .unknown
  imGrundbuchEingetragen : Evidence := .unknown
  sonderNachfolgerBetroffen : Evidence := .unknown
  deriving Repr

def Vereinbarung.abweichendZulaessig (v : Vereinbarung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !v.subject.isEmpty,
  fact abweichendeVereinbarungenSource
    "Es liegt eine abweichende Vereinbarung der Wohnungseigentümer vor" v.abweichendeVereinbarung,
  .deny (fact abweichendeVereinbarungenSource
    "Etwas anderes ist ausdrücklich bestimmt" v.ausdruecklichEntgegenstehend)]

def Vereinbarung.wirktGegenSondernachfolger (v : Vereinbarung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !v.subject.isEmpty,
  fact wirkungGegenSondernachfolgerSource
    "Es liegt eine Vereinbarung, deren Abänderung oder Aufhebung oder ein Beschluss aus einer Vereinbarung vor"
    v.geregelteArtFestgestellt,
  fact wirkungGegenSondernachfolgerSource
    "Die Regelung ist als Inhalt des Sondereigentums im Grundbuch eingetragen" v.imGrundbuchEingetragen,
  fact wirkungGegenSondernachfolgerSource
    "Ein Sondernachfolger eines Wohnungseigentümers ist betroffen" v.sonderNachfolgerBetroffen]

def Vereinbarung.findings (v : Vereinbarung) : List (Branch String) :=
  [⟨"weg-10-1-abweichende-vereinbarungen", [abweichendeVereinbarungenSource], v.subject,
      "Die abweichende Vereinbarung ist zulässig", v.abweichendZulaessig, none⟩,
   ⟨"weg-10-3-wirkung-gegen-sondernachfolger", [wirkungGegenSondernachfolgerSource], v.subject,
      "Die Regelung wirkt gegen den Sondernachfolger", v.wirktGegenSondernachfolger, none⟩]

/-! ## § 11 Aufhebung der Gemeinschaft -/

structure Aufhebung where
  subject : String
  aufhebungVerlangt : Evidence := .unknown
  wichtigerGrundFestgestellt : Evidence := .unknown
  zerstoerungsAusnahmeVereinbarung : Evidence := .unknown
  pfaendungsOderInsolvenzRechtGeltend : Evidence := .unknown
  deriving Repr

def Aufhebung.keinAnspruch (a : Aufhebung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !a.subject.isEmpty,
  fact keineAufhebungSource
    "Die Aufhebung der Gemeinschaft wird verlangt" a.aufhebungVerlangt,
  .deny (fact keineAufhebungSource
    "Eine abweichende Vereinbarung für den Fall der ganz oder teilweisen Zerstörung ohne bestehende Wiederaufbauverpflichtung liegt vor"
    a.zerstoerungsAusnahmeVereinbarung),
  .any [
    fact keineAufhebungSource
      "Ein wichtiger Grund für die Aufhebung ist festgestellt" a.wichtigerGrundFestgestellt,
    .deny (fact keineAufhebungSource
      "Ein wichtiger Grund für die Aufhebung ist festgestellt" a.wichtigerGrundFestgestellt)]]

def Aufhebung.pfaendungAusgeschlossen (a : Aufhebung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !a.subject.isEmpty,
  fact pfaendungAusgeschlossenSource
    "Ein Pfändungsgläubiger oder das Insolvenzrecht macht ein Recht auf Aufhebung der Gemeinschaft geltend"
    a.pfaendungsOderInsolvenzRechtGeltend]

def Aufhebung.findings (a : Aufhebung) : List (Branch String) :=
  [⟨"weg-11-1-keine-aufhebung", [keineAufhebungSource], a.subject,
      "Kein Wohnungseigentümer kann die Aufhebung der Gemeinschaft verlangen", a.keinAnspruch, none⟩,
   ⟨"weg-11-2-pfaendungsrecht-ausgeschlossen", [pfaendungAusgeschlossenSource], a.subject,
      "Das Aufhebungsrecht des Pfändungsgläubigers oder im Insolvenzverfahren ist ausgeschlossen",
      a.pfaendungAusgeschlossen, none⟩]

/-! ## § 12 Veräußerungsbeschränkung -/

structure Veraeusserung where
  subject : String
  vereinbarungAbs1Festgestellt : Evidence := .unknown
  zustimmungErteilt : Evidence := .unknown
  zustimmungVersagt : Evidence := .unknown
  wichtigerGrundFuerVersagung : Evidence := .unknown
  veraeusserungVorgenommen : Evidence := .unknown
  deriving Repr

def Veraeusserung.beschraenkungVereinbart (v : Veraeusserung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !v.subject.isEmpty,
  fact veraeusserungsbeschraenkungSource
    "Als Inhalt des Sondereigentums ist vereinbart, dass die Veräußerung der Zustimmung anderer Wohnungseigentümer oder eines Dritten bedarf"
    v.vereinbarungAbs1Festgestellt]

def Veraeusserung.versagungOhneWichtigenGrund (v : Veraeusserung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !v.subject.isEmpty,
  fact zustimmungWichtigerGrundSource
    "Die Zustimmung wurde versagt" v.zustimmungVersagt,
  .deny (fact zustimmungWichtigerGrundSource
    "Ein wichtiger Grund für die Versagung ist festgestellt" v.wichtigerGrundFuerVersagung)]

def Veraeusserung.unwirksamOhneZustimmung (v : Veraeusserung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !v.subject.isEmpty,
  fact unwirksamkeitOhneZustimmungSource
    "Eine Vereinbarung gemäß Absatz 1 ist getroffen" v.vereinbarungAbs1Festgestellt,
  fact unwirksamkeitOhneZustimmungSource
    "Eine Veräußerung oder ein Vertrag über eine solche Veräußerung liegt vor" v.veraeusserungVorgenommen,
  .deny (fact unwirksamkeitOhneZustimmungSource
    "Die erforderliche Zustimmung ist erteilt" v.zustimmungErteilt)]

def Veraeusserung.findings (v : Veraeusserung) : List (Branch String) :=
  [⟨"weg-12-1-veraeusserungsbeschraenkung", [veraeusserungsbeschraenkungSource], v.subject,
      "Die Veräußerung bedarf als Inhalt des Sondereigentums der Zustimmung",
      v.beschraenkungVereinbart, none⟩,
   ⟨"weg-12-2-zustimmung-nur-aus-wichtigem-grund", [zustimmungWichtigerGrundSource], v.subject,
      "Die Zustimmung durfte ohne wichtigen Grund nicht versagt werden",
      v.versagungOhneWichtigenGrund, none⟩,
   ⟨"weg-12-3-unwirksamkeit-ohne-zustimmung", [unwirksamkeitOhneZustimmungSource], v.subject,
      "Die Veräußerung oder der Verpflichtungsvertrag ist unwirksam",
      v.unwirksamOhneZustimmung, none⟩]

/-! ## § 13 Rechte aus dem Sondereigentum -/

structure Sondereigentum where
  subject : String
  gesetzEntgegenstehend : Evidence := .unknown
  verfahrenNachBeliebenFestgestellt : Evidence := .unknown
  deriving Repr

def Sondereigentum.rechteAusSondereigentum (s : Sondereigentum) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !s.subject.isEmpty,
  .deny (fact rechteSondereigentumSource
    "Das Gesetz steht dem Verfahren mit dem Sondereigentum entgegen" s.gesetzEntgegenstehend),
  fact rechteSondereigentumSource
    "Der Wohnungseigentümer verfährt mit seinem Sondereigentum nach Belieben, bewohnt, vermietet, verpachtet oder nutzt es in sonstiger Weise oder schließt andere von Einwirkungen aus"
    s.verfahrenNachBeliebenFestgestellt]

def Sondereigentum.findings (s : Sondereigentum) : List (Branch String) :=
  [⟨"weg-13-1-rechte-aus-dem-sondereigentum", [rechteSondereigentumSource], s.subject,
      "Der Wohnungseigentümer kann mit seinem Sondereigentum nach Belieben verfahren und andere von Einwirkungen ausschließen",
      s.rechteAusSondereigentum, none⟩]

/-! ## § 14 Pflichten gegenüber der Gemeinschaft -/

structure Gemeinschaftspflicht where
  subject : String
  regelwerkFestgestellt : Evidence := .unknown
  einwirkungFestgestellt : Evidence := .unknown
  einwirkungEntsprechendOderOhneNachteilUeberUnvermeidlichesMass : Evidence := .unknown
  deriving Repr

def Gemeinschaftspflicht.pflichtenGegenueberGemeinschaft (g : Gemeinschaftspflicht) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !g.subject.isEmpty,
  fact pflichtenGemeinschaftSource
    "Die gesetzlichen Regelungen, Vereinbarungen und Beschlüsse bestehen" g.regelwerkFestgestellt,
  fact pflichtenGemeinschaftSource
    "Das Betreten des Sondereigentums oder eine andere Einwirkung liegt vor" g.einwirkungFestgestellt,
  fact pflichtenGemeinschaftSource
    "Die Einwirkung entspricht Vereinbarungen oder Beschlüssen oder es erwächst kein Nachteil über das bei einem geordneten Zusammenleben unvermeidliche Maß hinaus"
    g.einwirkungEntsprechendOderOhneNachteilUeberUnvermeidlichesMass]

def Gemeinschaftspflicht.findings (g : Gemeinschaftspflicht) : List (Branch String) :=
  [⟨"weg-14-1-pflichten-gegenueber-der-gemeinschaft", [pflichtenGemeinschaftSource], g.subject,
      "Der Wohnungseigentümer muss die gesetzlichen Regelungen, Vereinbarungen und Beschlüsse einhalten und die Einwirkung dulden",
      g.pflichtenGegenueberGemeinschaft, none⟩]

/-! ## § 15 Pflichten Dritter -/

structure Dritter where
  subject : String
  gebrauchtOhneEigentum : Evidence := .unknown
  erhaltungFestgestellt : Evidence := .unknown
  erhaltungRechtzeitigAngekuendigt : Evidence := .unknown
  massnahmeUeberErhaltungHinaus : Evidence := .unknown
  monateVorlauf : Nat := 0
  textformAngekuendigt : Evidence := .unknown
  deriving Repr

def Dritter.duldungErhaltung (d : Dritter) : Guard := .all [
  .check "Der Nutzer ist bezeichnet" !d.subject.isEmpty,
  fact duldungDritterErhaltungSource
    "Der Nutzer gebraucht Wohnungseigentum, ohne Wohnungseigentümer zu sein" d.gebrauchtOhneEigentum,
  fact duldungDritterErhaltungSource
    "Die Erhaltung des gemeinschaftlichen Eigentums oder des Sondereigentums steht an" d.erhaltungFestgestellt,
  fact duldungDritterErhaltungSource
    "Die Erhaltung wurde rechtzeitig angekündigt" d.erhaltungRechtzeitigAngekuendigt]

def Dritter.duldungMassnahme (d : Dritter) : Guard := .all [
  .check "Der Nutzer ist bezeichnet" !d.subject.isEmpty,
  fact massnahmenDreiMonateSource
    "Der Nutzer gebraucht Wohnungseigentum, ohne Wohnungseigentümer zu sein" d.gebrauchtOhneEigentum,
  fact massnahmenDreiMonateSource
    "Es geht um eine Maßnahme, die über die Erhaltung hinausgeht" d.massnahmeUeberErhaltungHinaus,
  .check "Die Ankündigung erfolgte mindestens drei Monate vor Beginn" (d.monateVorlauf >= 3),
  fact massnahmenDreiMonateSource
    "Die Maßnahme wurde in Textform angekündigt" d.textformAngekuendigt]

def Dritter.findings (d : Dritter) : List (Branch String) :=
  [⟨"weg-15-1-duldung-dritter-erhaltung", [duldungDritterErhaltungSource], d.subject,
      "Der Nutzer hat die Erhaltung zu dulden", d.duldungErhaltung, none⟩,
   ⟨"weg-15-1-massnahmen-drei-monate-textform", [massnahmenDreiMonateSource], d.subject,
      "Der Nutzer hat die Maßnahme zu dulden", d.duldungMassnahme, none⟩]

/-! ## § 16 Nutzungen und Kosten -/

structure Kosten where
  subject : String
  anteilNum : Nat := 0
  anteilGesamt : Nat := 0
  kostenGesamt : Nat := 0
  anteilNachGrundbuchFestgestellt : Evidence := .unknown
  abweichendeVerteilungBeschlossen : Evidence := .unknown
  deriving Repr

def Kosten.anteil (k : Kosten) : Nat :=
  k.kostenGesamt * k.anteilNum / k.anteilGesamt

def Kosten.kostenNachAnteil (k : Kosten) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !k.subject.isEmpty,
  .check "Der Gesamtanteil ist positiv" (0 < k.anteilGesamt),
  .check "Die Kosten sind durch den Gesamtanteil ohne Rest teilbar"
    ((k.kostenGesamt * k.anteilNum) % k.anteilGesamt == 0),
  fact kostenNachAnteilSource
    "Der Anteil bestimmt sich nach dem im Grundbuch eingetragenen Verhältnis der Miteigentumsanteile"
    k.anteilNachGrundbuchFestgestellt,
  .deny (fact abweichendeKostenverteilungSource
    "Für diese Kosten ist eine abweichende Verteilung beschlossen" k.abweichendeVerteilungBeschlossen)]

def Kosten.abweichendeVerteilung (k : Kosten) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !k.subject.isEmpty,
  fact abweichendeKostenverteilungSource
    "Für einzelne Kosten oder eine bestimmte Kostenart wurde eine abweichende Verteilung beschlossen"
    k.abweichendeVerteilungBeschlossen]

def Kosten.findings (k : Kosten) : List (Branch String) :=
  [⟨"weg-16-2-kosten-nach-anteil", [kostenNachAnteilSource, abweichendeKostenverteilungSource], k.subject,
      s!"Der Wohnungseigentümer trägt {k.anteil} an den Kosten der Gemeinschaft", k.kostenNachAnteil, none⟩,
   ⟨"weg-16-2-abweichende-kostenverteilung", [abweichendeKostenverteilungSource], k.subject,
      "Für diese Kosten gilt die abweichende Verteilung", k.abweichendeVerteilung, none⟩]

/-! ## § 17 Entziehung des Wohnungseigentums -/

structure Entziehung where
  subject : String
  schwereVerletzungFestgestellt : Evidence := .unknown
  fortsetzungNichtZumutbar : Evidence := .unknown
  wiederholtGroeblichTrotzAbmahnung : Evidence := .unknown
  deriving Repr

def Entziehung.veraeusserungVerlangbar (e : Entziehung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !e.subject.isEmpty,
  fact entziehungSchwereVerletzungSource
    "Eine so schwere Verletzung der Pflichten gegenüber anderen Wohnungseigentümern oder der Gemeinschaft ist festgestellt"
    e.schwereVerletzungFestgestellt,
  fact entziehungSchwereVerletzungSource
    "Die Fortsetzung der Gemeinschaft mit ihm kann nicht mehr zugemutet werden" e.fortsetzungNichtZumutbar]

def Entziehung.absatz2Voraussetzungen (e : Entziehung) : Guard := .all [
  .check "Der Wohnungseigentümer ist bezeichnet" !e.subject.isEmpty,
  fact wiederholtGroeblichSource
    "Der Wohnungseigentümer verstößt trotz Abmahnung wiederholt gröblich gegen die Pflichten nach § 14 Absatz 1 und 2"
    e.wiederholtGroeblichTrotzAbmahnung,
  fact entziehungSchwereVerletzungSource
    "Eine so schwere Verletzung der Pflichten gegenüber anderen Wohnungseigentümern oder der Gemeinschaft ist festgestellt"
    e.schwereVerletzungFestgestellt,
  fact entziehungSchwereVerletzungSource
    "Die Fortsetzung der Gemeinschaft mit ihm kann nicht mehr zugemutet werden" e.fortsetzungNichtZumutbar]

def Entziehung.findings (e : Entziehung) : List (Branch String) :=
  [⟨"weg-17-1-veraeusserung-bei-schwerer-pflichtverletzung", [entziehungSchwereVerletzungSource], e.subject,
      "Die Gemeinschaft kann die Veräußerung des Wohnungseigentums verlangen",
      e.veraeusserungVerlangbar, none⟩,
   ⟨"weg-17-2-wiederholt-groeblich-trotz-abmahnung",
      [wiederholtGroeblichSource, entziehungSchwereVerletzungSource], e.subject,
      "Die Voraussetzungen des Absatzes 1 liegen vor", e.absatz2Voraussetzungen, none⟩]

namespace Examples

def vereinbarungNichtEingetragen : Vereinbarung :=
  { subject := "WE A", abweichendeVereinbarung := .yes, ausdruecklichEntgegenstehend := .no,
    geregelteArtFestgestellt := .yes, imGrundbuchEingetragen := .no, sonderNachfolgerBetroffen := .yes }

def vereinbarungEingetragen : Vereinbarung :=
  { vereinbarungNichtEingetragen with imGrundbuchEingetragen := .yes }

def aufhebungMitWichtigemGrund : Aufhebung :=
  { subject := "WE B", aufhebungVerlangt := .yes, wichtigerGrundFestgestellt := .yes,
    zerstoerungsAusnahmeVereinbarung := .no, pfaendungsOderInsolvenzRechtGeltend := .no }

def aufhebungDurchPfaendungsglaeubiger : Aufhebung :=
  { subject := "Pfändungsgläubiger P", aufhebungVerlangt := .yes, wichtigerGrundFestgestellt := .no,
    zerstoerungsAusnahmeVereinbarung := .no, pfaendungsOderInsolvenzRechtGeltend := .yes }

def versagungOhneGrund : Veraeusserung :=
  { subject := "WE C", vereinbarungAbs1Festgestellt := .yes, zustimmungErteilt := .no,
    zustimmungVersagt := .yes, wichtigerGrundFuerVersagung := .no, veraeusserungVorgenommen := .no }

def verkaufOhneZustimmung : Veraeusserung :=
  { subject := "WE D", vereinbarungAbs1Festgestellt := .yes, zustimmungErteilt := .no,
    zustimmungVersagt := .no, wichtigerGrundFuerVersagung := .no, veraeusserungVorgenommen := .yes }

def freiesSondereigentum : Sondereigentum :=
  { subject := "WE E", gesetzEntgegenstehend := .no, verfahrenNachBeliebenFestgestellt := .yes }

def duldungspflichtErfuellt : Gemeinschaftspflicht :=
  { subject := "WE F", regelwerkFestgestellt := .yes, einwirkungFestgestellt := .yes,
    einwirkungEntsprechendOderOhneNachteilUeberUnvermeidlichesMass := .yes }

def nutzerErhaltung : Dritter :=
  { subject := "Nutzer M", gebrauchtOhneEigentum := .yes, erhaltungFestgestellt := .yes,
    erhaltungRechtzeitigAngekuendigt := .yes, massnahmeUeberErhaltungHinaus := .no,
    monateVorlauf := 0, textformAngekuendigt := .no }

def nutzerMassnahme : Dritter :=
  { subject := "Nutzer N", gebrauchtOhneEigentum := .yes, erhaltungFestgestellt := .no,
    erhaltungRechtzeitigAngekuendigt := .no, massnahmeUeberErhaltungHinaus := .yes,
    monateVorlauf := 3, textformAngekuendigt := .yes }

def kostenExakt : Kosten :=
  { subject := "WE G", anteilNum := 1, anteilGesamt := 4, kostenGesamt := 1200,
    anteilNachGrundbuchFestgestellt := .yes, abweichendeVerteilungBeschlossen := .no }

def kostenNichtTeilbar : Kosten :=
  { kostenExakt with subject := "WE H", anteilGesamt := 3, kostenGesamt := 1000 }

def kostenAbweichend : Kosten :=
  { kostenExakt with subject := "WE I", abweichendeVerteilungBeschlossen := .yes }

def entziehungVoraussetzungenErfuellt : Entziehung :=
  { subject := "WE J", schwereVerletzungFestgestellt := .yes, fortsetzungNichtZumutbar := .yes,
    wiederholtGroeblichTrotzAbmahnung := .yes }

def entziehungVoraussetzungenFehlen : Entziehung :=
  { subject := "WE K", schwereVerletzungFestgestellt := .no, fortsetzungNichtZumutbar := .no,
    wiederholtGroeblichTrotzAbmahnung := .no }

theorem abweichende_vereinbarung_und_wirkung_gegen_sondernachfolger :
    vereinbarungNichtEingetragen.abweichendZulaessig.established ∧
    vereinbarungNichtEingetragen.wirktGegenSondernachfolger.established false ∧
    vereinbarungEingetragen.wirktGegenSondernachfolger.established ∧
    ({ vereinbarungNichtEingetragen with ausdruecklichEntgegenstehend := .yes } : Vereinbarung).abweichendZulaessig.established false := by
  decide

theorem keine_aufhebung_und_pfaendung_ausgeschlossen :
    aufhebungMitWichtigemGrund.keinAnspruch.established ∧
    aufhebungMitWichtigemGrund.pfaendungAusgeschlossen.established false ∧
    aufhebungDurchPfaendungsglaeubiger.pfaendungAusgeschlossen.established ∧
    ({ aufhebungMitWichtigemGrund with zerstoerungsAusnahmeVereinbarung := .yes } : Aufhebung).keinAnspruch.established false := by
  decide

theorem zustimmung_und_unwirksamkeit :
    versagungOhneGrund.beschraenkungVereinbart.established ∧
    versagungOhneGrund.versagungOhneWichtigenGrund.established ∧
    verkaufOhneZustimmung.unwirksamOhneZustimmung.established ∧
    ({ verkaufOhneZustimmung with zustimmungErteilt := .yes } : Veraeusserung).unwirksamOhneZustimmung.established false ∧
    ({ versagungOhneGrund with wichtigerGrundFuerVersagung := .yes } : Veraeusserung).versagungOhneWichtigenGrund.established false := by
  decide

theorem rechte_und_pflichten_aus_sondereigentum :
    freiesSondereigentum.rechteAusSondereigentum.established ∧
    ({ freiesSondereigentum with gesetzEntgegenstehend := .yes } : Sondereigentum).rechteAusSondereigentum.established false ∧
    duldungspflichtErfuellt.pflichtenGegenueberGemeinschaft.established ∧
    ({ duldungspflichtErfuellt with einwirkungEntsprechendOderOhneNachteilUeberUnvermeidlichesMass := .no } : Gemeinschaftspflicht).pflichtenGegenueberGemeinschaft.established false := by
  decide

theorem dulden_durch_dritte :
    nutzerErhaltung.duldungErhaltung.established ∧
    nutzerMassnahme.duldungMassnahme.established ∧
    ({ nutzerMassnahme with monateVorlauf := 2 } : Dritter).duldungMassnahme.established false ∧
    ({ nutzerMassnahme with textformAngekuendigt := .no } : Dritter).duldungMassnahme.established false := by
  decide

theorem kosten_nach_anteil_und_abweichende_verteilung :
    kostenExakt.anteil = 300 ∧
    kostenExakt.kostenNachAnteil.established ∧
    kostenNichtTeilbar.kostenNachAnteil.established false ∧
    kostenAbweichend.abweichendeVerteilung.established ∧
    kostenAbweichend.kostenNachAnteil.established false ∧
    kostenExakt.abweichendeVerteilung.established false := by
  decide

theorem entziehung_voraussetzungen :
    entziehungVoraussetzungenErfuellt.veraeusserungVerlangbar.established ∧
    entziehungVoraussetzungenErfuellt.absatz2Voraussetzungen.established ∧
    entziehungVoraussetzungenFehlen.veraeusserungVerlangbar.established false ∧
    entziehungVoraussetzungenFehlen.absatz2Voraussetzungen.established false ∧
    ({ entziehungVoraussetzungenErfuellt with wiederholtGroeblichTrotzAbmahnung := .no } : Entziehung).veraeusserungVerlangbar.established ∧
    ({ entziehungVoraussetzungenErfuellt with wiederholtGroeblichTrotzAbmahnung := .no } : Entziehung).absatz2Voraussetzungen.established false := by
  decide

private def demo (id description : String) (findings : List (Branch String)) (issue : String) : PackageCase :=
  ⟨"weg-" ++ id, description, findings, none, [], [issue]⟩

def cases : List PackageCase := [
  demo "10-1-abweichende-vereinbarung"
    "Die Wohnungseigentümer treffen eine abweichende Vereinbarung; sie ist nicht im Grundbuch eingetragen."
    vereinbarungNichtEingetragen.findings
    "Ob etwas anderes ausdrücklich bestimmt ist, ist festgestellt.",
  demo "10-3-wirkung-gegen-sondernachfolger"
    "Die Vereinbarung ist als Inhalt des Sondereigentums im Grundbuch eingetragen und betrifft einen Sondernachfolger."
    vereinbarungEingetragen.findings
    "Art der Regelung, Eintragung und Sondernachfolger sind festgestellt.",
  demo "11-1-aufhebung-wichtiger-grund"
    "Ein Wohnungseigentümer verlangt die Aufhebung der Gemeinschaft aus wichtigem Grund."
    aufhebungMitWichtigemGrund.findings
    "Der wichtige Grund und das Fehlen einer Zerstörungs-Ausnahmevereinbarung sind festgestellt.",
  demo "11-2-pfaendung-insolvenz"
    "Ein Pfändungsgläubiger macht ein Recht auf Aufhebung der Gemeinschaft geltend."
    aufhebungDurchPfaendungsglaeubiger.findings
    "Das geltend gemachte Pfändungs- oder Insolvenzrecht ist festgestellt.",
  demo "12-2-zustimmung-ohne-grund-versagt"
    "Die erforderliche Zustimmung wird versagt, ohne dass ein wichtiger Grund festgestellt ist."
    versagungOhneGrund.findings
    "Versagung und fehlender wichtiger Grund sind festgestellt.",
  demo "12-3-verkauf-ohne-zustimmung"
    "Das Wohnungseigentum wird verkauft, ohne dass die erforderliche Zustimmung erteilt ist."
    verkaufOhneZustimmung.findings
    "Veräußerungsbeschränkung, Veräußerung und fehlende Zustimmung sind festgestellt.",
  demo "13-1-freies-sondereigentum"
    "Der Wohnungseigentümer bewohnt und vermietet sein Sondereigentum und schließt andere aus."
    freiesSondereigentum.findings
    "Ein entgegenstehendes Gesetz ist nicht festgestellt.",
  demo "13-1-gesetz-steht-entgegen"
    "Ein Gesetz steht dem Verfahren mit dem Sondereigentum entgegen."
    ({ freiesSondereigentum with gesetzEntgegenstehend := .yes } : Sondereigentum).findings
    "Das entgegenstehende Gesetz ist festgestellt.",
  demo "14-1-duldung-und-einhaltung"
    "Eine Einwirkung entspricht den Vereinbarungen und verursacht keinen Nachteil über das unvermeidliche Maß hinaus."
    duldungspflichtErfuellt.findings
    "Regelwerk, Einwirkung und Maß des Nachteils sind festgestellt.",
  demo "14-1-nachteil-ueber-unvermeidliches-mass"
    "Aus der Einwirkung erwächst ein Nachteil über das bei einem geordneten Zusammenleben unvermeidliche Maß hinaus."
    ({ duldungspflichtErfuellt with einwirkungEntsprechendOderOhneNachteilUeberUnvermeidlichesMass := .no } : Gemeinschaftspflicht).findings
    "Der Nachteil über das unvermeidliche Maß hinaus ist festgestellt.",
  demo "15-erhaltung-durch-dritten"
    "Ein Nutzer duldet eine rechtzeitig angekündigte Erhaltung."
    nutzerErhaltung.findings
    "Gebrauch ohne Eigentum, Erhaltung und rechtzeitige Ankündigung sind festgestellt.",
  demo "15-massnahme-drei-monate-textform"
    "Eine Maßnahme über die Erhaltung hinaus wird drei Monate vorher in Textform angekündigt."
    nutzerMassnahme.findings
    "Textform und dreimonatiger Vorlauf sind festgestellt; monateVorlauf ist 3.",
  demo "15-massnahme-zwei-monate"
    "Eine Maßnahme über die Erhaltung hinaus wird nur zwei Monate vorher in Textform angekündigt."
    ({ nutzerMassnahme with monateVorlauf := 2 } : Dritter).findings
    "Der zweimonatige Vorlauf liegt unter der Drei-Monats-Grenze.",
  demo "16-2-kosten-exakt"
    "Ein Wohnungseigentümer mit einem Viertel Anteil trägt 300 von 1200 Gesamtkosten."
    kostenExakt.findings
    "Anteile, Gesamtkosten und Grundbuchverhältnis sind festgestellt; 1200 * 1 ist durch 4 teilbar.",
  demo "16-2-kosten-nicht-teilbar"
    "Ein Drittel von 1000 Gesamtkosten ist im Nat-Modell nicht ohne Rest teilbar."
    kostenNichtTeilbar.findings
    "Teilbarkeit durch den Gesamtanteil ist nicht gegeben; Rundung ist nicht modelliert.",
  demo "16-2-abweichende-kostenverteilung"
    "Für eine bestimmte Kostenart ist eine abweichende Verteilung beschlossen."
    kostenAbweichend.findings
    "Die abweichende Verteilung für diese Kostenart ist festgestellt.",
  demo "17-entziehung-voraussetzungen-erfuellt"
    "Trotz Abmahnung verstößt der Eigentümer wiederholt gröblich und die Fortsetzung ist unzumutbar."
    entziehungVoraussetzungenErfuellt.findings
    "Schwere Verletzung, Unzumutbarkeit und wiederholtes gröbliches Verhalten trotz Abmahnung sind festgestellt.",
  demo "17-entziehung-voraussetzungen-fehlen"
    "Weder eine schwere Verletzung noch wiederholtes gröbliches Verhalten trotz Abmahnung ist festgestellt."
    entziehungVoraussetzungenFehlen.findings
    "Schwere Verletzung, Unzumutbarkeit und gröblicher Verstoß sind nicht festgestellt."
]

end Examples

def package : Package :=
  ⟨"rechtsverhaeltnis-kosten", "Rechtsverhältnis der Wohnungseigentümer und Kosten (§§ 10–17 WEG)", Examples.cases⟩

end GermanLegalLean.WEG.RechtsverhaeltnisKosten
