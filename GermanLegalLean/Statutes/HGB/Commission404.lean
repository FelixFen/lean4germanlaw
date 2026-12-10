import GermanLegalLean.Statutes.HGB.Commission398

namespace GermanLegalLean.HGB.Commission404

abbrev lienSource := "hgb.404.1.commission-pledge-also-at-self-entry"
abbrev satisfactionSource := "hgb.404.1.satisfaction-also-at-self-entry"

structure Review where
  secured : Commission398.Review
  validSelfEntry : Evidence
  deriving Repr

def Review.selfEntry (r : Review) (source : String) : Guard :=
  .fact "Die konkrete Kommission wurde wirksam durch Selbsteintritt ausgeführt"
    r.validSelfEntry [source]

def Review.lien (r : Review) : Guard :=
  .all [r.selfEntry lienSource, r.secured.security.lien]

def Review.satisfaction (r : Review) : Guard :=
  .all [r.selfEntry satisfactionSource, r.secured.satisfaction]

end GermanLegalLean.HGB.Commission404
