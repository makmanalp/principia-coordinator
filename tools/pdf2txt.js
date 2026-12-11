ObjC.import('PDFKit'); ObjC.import('Foundation');
function run(argv){ var d=$.PDFDocument.alloc.initWithURL($.NSURL.fileURLWithPath(argv[0])); var s=d.string; s.writeToFileAtomicallyEncodingError(argv[1],true,$.NSUTF8StringEncoding,null); return d.pageCount; }
